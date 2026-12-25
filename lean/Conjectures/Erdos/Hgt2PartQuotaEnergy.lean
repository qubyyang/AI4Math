import Mathlib

open Finset

namespace HgtQuota

variable {V I : Type} [DecidableEq V] [DecidableEq I]

private def tests (W : Finset V) (c : V → I) (S : Finset I) :=
  W.powerset.filter (fun E => E.image c = S ∧ E.card = S.card)

omit [DecidableEq V] in
private lemma mem_tests {W E : Finset V} {c : V → I} {S : Finset I} :
    E ∈ tests W c S ↔ E ⊆ W ∧ E.image c = S ∧ Set.InjOn c (E : Set V) := by
  rw [tests, mem_filter, mem_powerset, ← card_image_iff]
  constructor
  · rintro ⟨h, rfl, hc⟩
    exact ⟨h, rfl, hc.symm⟩
  · rintro ⟨h, rfl, hc⟩
    exact ⟨h, rfl, hc.symm⟩

private lemma split_mass (W : Finset V) (c : V → I) (p : V → ℝ)
    (S : Finset I) (F : Finset V) (hF : F ⊆ W)
    (hi : Set.InjOn c (F : Set V)) (hs : F.image c ⊆ S) :
    (∑ E ∈ tests W c S with F ⊆ E, ∏ i ∈ E, p i) =
      (∏ i ∈ F, p i) * ∑ G ∈ tests W c (S \ F.image c), ∏ i ∈ G, p i := by
  have hd : ∀ G ∈ tests W c (S \ F.image c), Disjoint (F.image c) (G.image c) := by
    intro G hG
    rw [(mem_tests.mp hG).2.1]
    exact Finset.disjoint_sdiff
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun E _ => E \ F) (fun G _ => F ∪ G) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨he, hf⟩ := mem_filter.mp hE
    obtain ⟨hw, hc, hin⟩ := mem_tests.mp he
    refine mem_tests.mpr ⟨sdiff_subset.trans hw, ?_, hin.mono (coe_subset.mpr sdiff_subset)⟩
    rw [image_sdiff_of_injOn hin hf, hc]
  · intro G hG
    obtain ⟨hw, hc, hin⟩ := mem_tests.mp hG
    refine mem_filter.mpr ⟨mem_tests.mpr ⟨union_subset hF hw, ?_, ?_⟩, subset_union_left⟩
    · rw [image_union, hc, union_sdiff_of_subset hs]
    · rw [coe_union, Set.injOn_union (disjoint_coe.mpr (hd G hG).of_image_finset)]
      refine ⟨hi, hin, ?_⟩
      intro x hx y hy hxy
      exact Finset.disjoint_left.mp (hd G hG) (mem_image_of_mem c hx)
        (mem_image.mpr ⟨y, hy, hxy.symm⟩)
  · intro E he
    exact union_sdiff_of_subset (mem_filter.mp he).2
  · intro G hg
    exact union_sdiff_cancel_left (hd G hg).of_image_finset
  · intro E he
    have hf := (mem_filter.mp he).2
    rw [← Finset.prod_union (Finset.disjoint_sdiff : Disjoint F (E \ F)),
      union_sdiff_of_subset hf]

private lemma total_mass (W : Finset V) (c : V → I) (p : V → ℝ)
    (hp : ∀ j ∈ W.image c, (∑ i ∈ W with c i = j, p i) = 1)
    (S : Finset I) (hs : S ⊆ W.image c) :
    (∑ E ∈ tests W c S, ∏ i ∈ E, p i) = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have he : tests W c ∅ = {∅} := by
      ext E
      rw [mem_tests, image_eq_empty, mem_singleton]
      constructor
      · exact fun h => h.2.1
      · rintro rfl
        simp
    rw [he, sum_singleton, prod_empty]
  | @insert j S hj ih =>
    have hS : S ⊆ W.image c := (subset_insert j S).trans hs
    let B := W.filter (fun i => c i = j)
    calc
      _ = ∑ E ∈ tests W c (insert j S), ∑ i ∈ B,
          if ({i} : Finset V) ⊆ E then (∏ k ∈ E, p k) else 0 := by
        refine sum_congr rfl ?_
        intro E hE
        obtain ⟨hw, hc, hin⟩ := mem_tests.mp hE
        have hjE : j ∈ E.image c := by rw [hc]; exact mem_insert_self j S
        obtain ⟨i, hi, hij⟩ := mem_image.mp hjE
        have hib : i ∈ B := mem_filter.mpr ⟨hw hi, hij⟩
        rw [sum_eq_single_of_mem i hib, ite_eq_left (singleton_subset_iff.mpr hi)]
        intro k hk hki
        apply ite_eq_right
        intro hkE
        exact hki (hin (singleton_subset_iff.mp hkE) hi
          ((mem_filter.mp hk).2.trans hij.symm))
      _ = ∑ i ∈ B, p i := by
        rw [Finset.sum_comm]
        refine sum_congr rfl ?_
        intro i hi
        obtain ⟨hw, hc⟩ := mem_filter.mp hi
        have hin : Set.InjOn c (↑({i} : Finset V) : Set V) := by simp
        have hsub : ({i} : Finset V).image c ⊆ insert j S := by simp [hc]
        rw [← Finset.sum_filter, split_mass W c p (insert j S) {i}
          (singleton_subset_iff.mpr hw) hin hsub, image_singleton, hc,
          sdiff_singleton_eq_erase, erase_insert hj, ih hS, prod_singleton, mul_one]
      _ = 1 := hp j (hs (mem_insert_self j S))

private lemma exchange (W : Finset V) (H : Finset (Finset V))
    (hw : ∀ E ∈ H, E ⊆ W) (m z : Finset V → ℝ) :
    (∑ E ∈ H, m E * ∑ F ∈ E.powerset, z F) =
      ∑ F ∈ W.powerset, (∑ E ∈ H with F ⊆ E, m E) * z F := by
  calc
    _ = ∑ E ∈ H, ∑ F ∈ W.powerset, if F ⊆ E then m E * z F else 0 := by
      refine sum_congr rfl ?_
      intro E hE
      have he : W.powerset.filter (fun F => F ⊆ E) = E.powerset := by
        ext F
        simp only [mem_filter, mem_powerset]
        exact ⟨And.right, fun h => ⟨h.trans (hw E hE), h⟩⟩
      rw [← Finset.sum_filter, he, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl ?_
      intro F _
      rw [← Finset.sum_filter, Finset.sum_mul]

omit [DecidableEq V] in
private lemma quadratic_min (D : Finset (Finset V)) (w y z : Finset V → ℝ)
    (hw : ∀ F ∈ D, 0 ≤ w F)
    (h : (∑ F ∈ D, w F * y F * y F) ≤ ∑ F ∈ D, w F * y F * z F) :
    (∑ F ∈ D, w F * y F ^ 2) ≤ ∑ F ∈ D, w F * z F ^ 2 := by
  have ht : (∑ F ∈ D, 2 * (w F * y F * z F)) ≤
      ∑ F ∈ D, (w F * y F ^ 2 + w F * z F ^ 2) := by
    refine sum_le_sum ?_
    intro F hF
    linarith only [mul_nonneg (hw F hF) (sq_nonneg (y F - z F))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at ht
  simp only [pow_two, ← mul_assoc] at ht ⊢
  linarith only [h, ht]

private lemma weight_identity (a b t r z : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    r * (a * t * ((a * b)⁻¹ / r) * z) = t / b * z := by
  field_simp <;> ring

end HgtQuota

open HgtQuota

theorem Conjectures.Erdos.Hgt2PartQuotaEnergy : (∀ (V I : Type) [DecidableEq V] [DecidableEq I] (W : Finset V) (c : V → I)
  (q : V → ℝ) (a : Finset I → ℝ),
  W.Nonempty → (∀ i ∈ W, 0 < q i) → (∀ S, 0 < a S) →
  let J := W.image c
  let H := W.powerset.filter (fun E => E.image c = J ∧ E.card = J.card)
  let Q := fun j => ∑ i ∈ W with c i = j, q i
  let R := ∑ S ∈ J.powerset.erase ∅, (a S * ∏ j ∈ S, Q j)⁻¹
  let ok := fun y : Finset V → ℝ =>
    y ∅ = 0 ∧ (∀ F, 0 ≤ y F ∧ y F ≤ 1) ∧ (∀ E ∈ H, 1 ≤ ∑ F ∈ E.powerset, y F)
  let cost := fun y : Finset V → ℝ =>
    ∑ F ∈ W.powerset, a (F.image c) * (∏ i ∈ F, q i) * (y F)^2
  ∃ y, ok y ∧ R * cost y = 1 ∧ ∀ z, ok z → cost y ≤ cost z) := by
  classical
  intro V I _ _ W c q a hW hq ha J H Q R ok cost
  let K := J.powerset.erase ∅
  let b : Finset I → ℝ := fun S => (a S * ∏ j ∈ S, Q j)⁻¹
  have hQ : ∀ j ∈ J, 0 < Q j := by
    intro j hj
    obtain ⟨i, hi, hc⟩ := mem_image.mp hj
    exact sum_pos (fun k hk => hq k (mem_filter.mp hk).1)
      ⟨i, mem_filter.mpr ⟨hi, hc⟩⟩
  have hb : ∀ S ∈ K, 0 < b S := by
    intro S hS
    have hs := mem_powerset.mp (mem_erase.mp hS).2
    exact inv_pos.mpr (mul_pos (ha S) (prod_pos (fun j hj => hQ j (hs hj))))
  have hR : 0 < R := sum_pos hb
    ⟨J, mem_erase.mpr ⟨(hW.image c).ne_empty, mem_powerset_self J⟩⟩
  let d : Finset I → ℝ := fun S => if S ∈ K then b S / R else 0
  let y : Finset V → ℝ := fun F =>
    if Set.InjOn c (F : Set V) then d (F.image c) else 0
  have htest : ∀ E ∈ H, E ⊆ W ∧ E.image c = J ∧ Set.InjOn c (E : Set V) :=
    fun _ he => mem_tests.mp he
  have htight : ∀ E ∈ H, (∑ F ∈ E.powerset, y F) = 1 := by
    intro E he
    obtain ⟨_, hc, hin⟩ := htest E he
    calc
      _ = ∑ F ∈ E.powerset, d (F.image c) := by
        refine sum_congr rfl ?_
        intro F hF
        exact ite_eq_left (hin.mono (coe_subset.mpr (mem_powerset.mp hF)))
      _ = ∑ S ∈ J.powerset, d S := by
        rw [← hc, powerset_image, sum_image (image_injOn_powerset_of_injOn hin)]
      _ = ∑ S ∈ K, b S / R := by
        have hf : J.powerset.filter (fun S => S ∈ K) = K := by
          ext S
          rw [mem_filter]
          exact ⟨And.right, fun h => ⟨(mem_erase.mp h).2, h⟩⟩
        unfold d
        rw [← Finset.sum_filter, hf]
      _ = 1 := by rw [← Finset.sum_div]; exact div_self hR.ne'
  have hy : ok y := by
    refine ⟨?_, ?_, fun E he => (htight E he).ge⟩
    · simp [y, d, K]
    · intro F
      by_cases hi : Set.InjOn c (F : Set V)
      · by_cases hk : F.image c ∈ K
        · simp only [y, ite_eq_left hi, d, ite_eq_left hk]
          exact ⟨(div_pos (hb _ hk) hR).le, (div_le_one hR).mpr
            (single_le_sum (fun S hS => (hb S hS).le) hk)⟩
        · simp [y, hi, d, hk]
      · simp [y, hi]
  let p : V → ℝ := fun i => q i / Q (c i)
  let m : Finset V → ℝ := fun E => ∏ i ∈ E, p i
  have hp : ∀ j ∈ J, (∑ i ∈ W with c i = j, p i) = 1 := by
    intro j hj
    calc
      _ = ∑ i ∈ W with c i = j, q i / Q j := by
        refine sum_congr rfl ?_
        intro i hi
        unfold p
        rw [(mem_filter.mp hi).2]
      _ = 1 := by rw [← Finset.sum_div]; exact div_self (hQ j hj).ne'
  have hm : (∑ E ∈ H, m E) = 1 := total_mass W c p hp J (Subset.refl _)
  let w : Finset V → ℝ := fun F => a (F.image c) * ∏ i ∈ F, q i
  have hlin : ∀ z : Finset V → ℝ, z ∅ = 0 →
      R * (∑ F ∈ W.powerset, w F * y F * z F) =
        ∑ E ∈ H, m E * ∑ F ∈ E.powerset, z F := by
    intro z hz
    rw [exchange W H (fun E he => (htest E he).1) m z, Finset.mul_sum]
    refine sum_congr rfl ?_
    intro F hf
    have hF := mem_powerset.mp hf
    by_cases hem : F = ∅
    · simp [hem, hz]
    by_cases hi : Set.InjOn c (F : Set V)
    · have hs : F.image c ⊆ J := image_subset_image hF
      have hk : F.image c ∈ K :=
        mem_erase.mpr ⟨fun h => hem (image_eq_empty.mp h), mem_powerset.mpr hs⟩
      have hext : (∑ E ∈ H with F ⊆ E, m E) = m F := by
        exact (split_mass W c p J F hF hi hs).trans (by
          rw [total_mass W c p hp (J \ F.image c) sdiff_subset, mul_one])
      have hprod : m F = (∏ i ∈ F, q i) / ∏ j ∈ F.image c, Q j := by
        unfold m p
        rw [Finset.prod_div_distrib, prod_image hi]
      rw [hext, hprod]
      simp only [y, ite_eq_left hi, d, ite_eq_left hk, b, w]
      exact weight_identity _ _ _ _ _ (ha _) (prod_pos (fun j hj => hQ j (hs hj))) hR
    · have he : (H.filter (fun E => F ⊆ E)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro E hE
        obtain ⟨he, hs⟩ := mem_filter.mp hE
        exact hi ((htest E he).2.2.mono (coe_subset.mpr hs))
      rw [he, sum_empty]
      simp [y, hi]
  have heq : R * (∑ F ∈ W.powerset, w F * y F * y F) = 1 := by
    rw [hlin y hy.1, ← hm]
    refine sum_congr rfl ?_
    intro E he
    rw [htight E he, mul_one]
  refine ⟨y, hy, ?_, ?_⟩
  · simpa only [cost, w, pow_two, mul_assoc] using heq
  · intro z hz
    apply quadratic_min W.powerset w y z
    · intro F hf
      exact (mul_pos (ha _) (prod_pos (fun i hi => hq i (mem_powerset.mp hf hi)))).le
    apply (mul_le_mul_iff_right₀ hR).mp
    rw [heq, hlin z hz.1, ← hm]
    refine sum_le_sum ?_
    intro E he
    have hme : 0 ≤ m E := by
      apply prod_nonneg
      intro i hi
      have hw := (htest E he).1 hi
      exact (div_pos (hq i hw) (hQ _ (mem_image_of_mem c hw))).le
    exact le_mul_of_one_le_right hme (hz.2.2 E he)
