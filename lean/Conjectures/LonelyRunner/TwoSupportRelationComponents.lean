import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Finset
open scoped BigOperators ComplexConjugate

namespace Conjectures.LonelyRunner

/-! ## The relation graph and its short relations -/

private def supportEdge {p : ℕ} (u : Fin 11 → ZMod p) (i j : Fin 11) : Prop :=
  i ≠ j ∧ ∃ (a b : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ 378 ∧
    b.natAbs ≤ 378 ∧ (a : ZMod p) * u i + (b : ZMod p) * u j = 0

private theorem supportEdge_symm {p : ℕ} (u : Fin 11 → ZMod p) :
    ∀ ⦃i j⦄, supportEdge u i j → supportEdge u j i := by
  rintro i j ⟨hne, a, b, ha, hb, hA, hB, he⟩
  exact ⟨hne.symm, b, a, hb, ha, hB, hA, by rwa [add_comm]⟩

private theorem small_cast {p : ℕ} {a : ℤ} (ha : a.natAbs < p)
    (hz : (a : ZMod p) = 0) : a = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
  have hd' : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  by_contra hn
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd')) ha

private theorem frequency_box {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    (u : Fin 11 → ZMod p) (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : i ≠ j) (hc : ¬ supportEdge u i j) : 379 ^ 2 ≤ p := by
  let f : Fin 379 × Fin 379 → ZMod p := fun x =>
    (x.1.val : ZMod p) * u i + (x.2.val : ZMod p) * u j
  have hf : Function.Injective f := by
    intro x y he
    let a : ℤ := (x.1.val : ℤ) - y.1.val
    let b : ℤ := (x.2.val : ℤ) - y.2.val
    have ha : a.natAbs ≤ 378 := by
      have := x.1.isLt
      have := y.1.isLt
      omega
    have hb : b.natAbs ≤ 378 := by
      have := x.2.isLt
      have := y.2.isLt
      omega
    have hab : (a : ZMod p) * u i + (b : ZMod p) * u j = 0 := by
      simp only [a, b, Int.cast_sub, Int.cast_natCast, sub_mul]
      have h := sub_eq_zero.mpr he
      change (_ * u i + _ * u j) - (_ * u i + _ * u j) = 0 at h
      simpa only [sub_eq_add_neg, neg_add_rev, add_assoc, add_left_comm, add_comm] using h
    have haz : a = 0 := by
      by_contra hn
      by_cases hbz : b = 0
      · apply hn
        apply small_cast (p := p) (ha.trans_lt (by omega))
        exact (mul_eq_zero.mp (by simpa [hbz] using hab)).resolve_right (hu i)
      · exact hc ⟨hij, a, b, hn, hbz, ha, hb, hab⟩
    have hbz : b = 0 := by
      apply small_cast (p := p) (hb.trans_lt (by omega))
      exact (mul_eq_zero.mp (by simpa [haz] using hab)).resolve_right (hu j)
    apply Prod.ext <;> apply Fin.ext
    · omega
    · omega
  simpa [pow_two, ZMod.card p] using Fintype.card_le_of_injective f hf

private theorem support_reach_symm {p : ℕ} {u : Fin 11 → ZMod p} {i j : Fin 11}
    (h : Relation.ReflTransGen (supportEdge u) i j) :
    Relation.ReflTransGen (supportEdge u) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (supportEdge_symm u he)).trans ih

private theorem three_components {p : ℕ} (u : Fin 11 → ZMod p)
    (h : ¬ ∃ i j : Fin 11, ∀ k : Fin 11,
      Relation.ReflTransGen (supportEdge u) i k ∨
        Relation.ReflTransGen (supportEdge u) j k) :
    ∃ a b c : Fin 11,
      ¬ Relation.ReflTransGen (supportEdge u) a b ∧
      ¬ Relation.ReflTransGen (supportEdge u) a c ∧
      ¬ Relation.ReflTransGen (supportEdge u) b c := by
  classical
  let a : Fin 11 := 0
  have hnot (j : Fin 11) : ∃ k,
      ¬ Relation.ReflTransGen (supportEdge u) a k ∧
      ¬ Relation.ReflTransGen (supportEdge u) j k := by
    by_contra hn
    apply h
    refine ⟨a, j, fun k => ?_⟩
    by_cases hk : Relation.ReflTransGen (supportEdge u) a k
    · exact Or.inl hk
    · exact Or.inr (by by_contra hj; exact hn ⟨k, hk, hj⟩)
  obtain ⟨b, hab, _⟩ := hnot a
  obtain ⟨c, hac, hbc⟩ := hnot b
  exact ⟨a, b, c, hab, hac, hbc⟩

private theorem cross_anchors {p : ℕ} {u : Fin 11 → ZMod p} {a b c : Fin 11}
    (hab : ¬ Relation.ReflTransGen (supportEdge u) a b)
    (hac : ¬ Relation.ReflTransGen (supportEdge u) a c)
    (hbc : ¬ Relation.ReflTransGen (supportEdge u) b c) (i : Fin 11) :
    ∃ j ∈ ({a, b, c} : Finset (Fin 11)), ∃ k ∈ ({a, b, c} : Finset (Fin 11)),
      ¬ Relation.ReflTransGen (supportEdge u) i j ∧
      ¬ Relation.ReflTransGen (supportEdge u) i k ∧
      ¬ Relation.ReflTransGen (supportEdge u) j k := by
  classical
  by_cases hia : Relation.ReflTransGen (supportEdge u) i a
  · exact ⟨b, by simp, c, by simp, fun hib => hab ((support_reach_symm hia).trans hib),
      fun hic => hac ((support_reach_symm hia).trans hic), hbc⟩
  · by_cases hib : Relation.ReflTransGen (supportEdge u) i b
    · exact ⟨a, by simp, c, by simp, hia,
        fun hic => hbc ((support_reach_symm hib).trans hic), hac⟩
    · exact ⟨a, by simp, b, by simp, hia, hib, hab⟩

private theorem cross_cancel {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : i ≠ j) (hcross : ¬ supportEdge u i j) {a b : ℤ}
    (ha : a.natAbs ≤ 378) (hb : b.natAbs ≤ 378)
    (h : (a : ZMod p) * u i + (b : ZMod p) * u j = 0) :
    a = 0 ∧ b = 0 := by
  by_cases haz : a = 0
  · refine ⟨haz, small_cast (p := p) (hb.trans_lt (by omega)) ?_⟩
    exact (mul_eq_zero.mp (by simpa [haz] using h)).resolve_right (hu j)
  · by_cases hbz : b = 0
    · have ha0 : (a : ZMod p) = 0 :=
        (mul_eq_zero.mp (by simpa [hbz] using h)).resolve_right (hu i)
      exact False.elim (haz (small_cast (p := p) (ha.trans_lt (by omega)) ha0))
    · exact False.elim (hcross ⟨hij, a, b, haz, hbz, ha, hb, h⟩)

private theorem cross_reach_cancel {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j) {a b : ℤ}
    (ha : a.natAbs ≤ 378) (hb : b.natAbs ≤ 378)
    (h : (a : ZMod p) * u i + (b : ZMod p) * u j = 0) :
    a = 0 ∧ b = 0 := by
  refine cross_cancel hp hu (i := i) (j := j) (fun he => hij (he ▸ Relation.ReflTransGen.refl))
    (fun he => hij (Relation.ReflTransGen.single he)) ha hb h

/-! ## The discrete Fourier averages across components -/

private abbrev Frequency := {k : ℤ // k ∈ Finset.Icc (-189 : ℤ) 189}

private theorem freq_abs (a : Frequency) : a.val.natAbs ≤ 189 := by
  have ha := Finset.mem_Icc.mp a.property
  omega

private theorem freq_sub_abs (a b : Frequency) : (a.val - b.val).natAbs ≤ 378 := by
  have ha := Finset.mem_Icc.mp a.property
  have hb := Finset.mem_Icc.mp b.property
  omega

private abbrev Resonance {p : ℕ} (v w y : ZMod p) :=
  {k : Frequency × Frequency × Frequency //
    (k.1.val : ZMod p) * v + (k.2.1.val : ZMod p) * w +
      (k.2.2.val : ZMod p) * y = 0}

private theorem resonance_projections {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j k : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j)
    (hik : ¬ Relation.ReflTransGen (supportEdge u) i k)
    (hjk : ¬ Relation.ReflTransGen (supportEdge u) j k) :
    Function.Injective (fun a : Resonance (u i) (u j) (u k) => a.val.1) ∧
    Function.Injective (fun a : Resonance (u i) (u j) (u k) => a.val.2.1) ∧
    Function.Injective (fun a : Resonance (u i) (u j) (u k) => a.val.2.2) := by
  have step (a b : Resonance (u i) (u j) (u k)) :
      ((a.val.1.val - b.val.1.val : ℤ) : ZMod p) * u i +
      ((a.val.2.1.val - b.val.2.1.val : ℤ) : ZMod p) * u j +
      ((a.val.2.2.val - b.val.2.2.val : ℤ) : ZMod p) * u k = 0 := by
    rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, sub_mul, sub_mul, sub_mul]
    linear_combination a.property - b.property
  constructor
  · intro a b he
    have hs := step a b
    change a.val.1 = b.val.1 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, zero_add] at hs
    obtain ⟨hx, hy⟩ := cross_reach_cancel hp hu hjk
      (freq_sub_abs a.val.2.1 b.val.2.1) (freq_sub_abs a.val.2.2 b.val.2.2) hs
    exact Subtype.ext (Prod.ext he (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Subtype.ext (sub_eq_zero.mp hy))))
  constructor
  · intro a b he
    have hs := step a b
    change a.val.2.1 = b.val.2.1 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, add_zero] at hs
    obtain ⟨hx, hy⟩ := cross_reach_cancel hp hu hik
      (freq_sub_abs a.val.1 b.val.1) (freq_sub_abs a.val.2.2 b.val.2.2) hs
    exact Subtype.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Prod.ext he (Subtype.ext (sub_eq_zero.mp hy))))
  · intro a b he
    have hs := step a b
    change a.val.2.2 = b.val.2.2 at he
    rw [he, sub_self, Int.cast_zero, zero_mul, add_zero] at hs
    obtain ⟨hx, hy⟩ := cross_reach_cancel hp hu hij
      (freq_sub_abs a.val.1 b.val.1) (freq_sub_abs a.val.2.1 b.val.2.1) hs
    exact Subtype.ext (Prod.ext (Subtype.ext (sub_eq_zero.mp hx))
      (Prod.ext (Subtype.ext (sub_eq_zero.mp hy)) he))

noncomputable section

private def mode {p : ℕ} [NeZero p] (v l : ZMod p) (a : Frequency) : ℂ :=
  ZMod.stdAddChar ((a.val : ZMod p) * v * l)

private def series {p : ℕ} [NeZero p] (v : ZMod p) (c : Frequency → ℂ) (l : ZMod p) : ℂ :=
  ∑ a, c a * mode v l a

private def meanC {p : ℕ} [NeZero p] (f : ZMod p → ℂ) : ℂ :=
  (∑ l, f l) / (p : ℂ)

private theorem char_sum {p : ℕ} [NeZero p] (t : ZMod p) :
    ∑ l : ZMod p, ZMod.stdAddChar (t * l) = if t = 0 then (p : ℂ) else 0 := by
  classical
  split_ifs with h
  · simp [h, ZMod.card p]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

private theorem mean_chars {p : ℕ} [NeZero p] {A : Type*} [Fintype A]
    (t : A → ZMod p) (c : A → ℂ) :
    meanC (fun l => ∑ a, c a * ZMod.stdAddChar (t a * l)) =
      ∑ a, if t a = 0 then c a else 0 := by
  classical
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold meanC
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, char_sum]
  split_ifs <;> simp [hp]

private theorem pair_mean {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j) (c d : Frequency → ℂ) :
    let z : Frequency := ⟨0, by decide⟩
    meanC (fun l => series (u i) c l * series (u j) d l) = c z * d z := by
  classical
  let z : Frequency := ⟨0, by decide⟩
  change _ = c z * d z
  let t (a : Frequency × Frequency) : ZMod p := (a.1.val : ZMod p) * u i +
    (a.2.val : ZMod p) * u j
  let e (a : Frequency × Frequency) : ℂ := c a.1 * d a.2
  have heq (l : ZMod p) : series (u i) c l * series (u j) d l =
      ∑ a : Frequency × Frequency, e a * ZMod.stdAddChar (t a * l) := by
    rw [series, series, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [e, t, mode, add_mul, AddChar.map_add_eq_mul]
    ac_rfl
  simp only [heq, mean_chars]
  have hz : t (z, z) = 0 := by simp [t, z]
  rw [Finset.sum_eq_single (z, z)]
  · simp [hz, e]
  · intro a _ ha
    apply ite_eq_right
    intro ht
    obtain ⟨h₁, h₂⟩ := cross_reach_cancel hp hu hij
      ((freq_abs a.1).trans (by decide)) ((freq_abs a.2).trans (by decide)) ht
    exact ha (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
  · simp

private theorem triple_mean {p : ℕ} [NeZero p] (v w y : ZMod p)
    (c d e : Frequency → ℂ) :
    meanC (fun l => series v c l * series w d l * series y e l) =
      ∑ a : Resonance v w y, c a.val.1 * d a.val.2.1 * e a.val.2.2 := by
  classical
  let t (a : Frequency × Frequency × Frequency) : ZMod p :=
    (a.1.val : ZMod p) * v + (a.2.1.val : ZMod p) * w + (a.2.2.val : ZMod p) * y
  let f (a : Frequency × Frequency × Frequency) : ℂ := c a.1 * d a.2.1 * e a.2.2
  have heq (l : ZMod p) : series v c l * series w d l * series y e l =
      ∑ a : Frequency × Frequency × Frequency, f a * ZMod.stdAddChar (t a * l) := by
    rw [mul_assoc, series, series, series, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [f, t, mode, add_mul, AddChar.map_add_eq_mul]
    ac_rfl
  simp only [heq, mean_chars]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter (fun a => t a = 0))
    (p := fun a => t a = 0) (fun a => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f

private theorem sum_comp_le {A B : Type*} [Fintype A] [Fintype B]
    (g : A → B) (hg : Function.Injective g) (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ a, f (g a)) ≤ ∑ b, f b := by
  classical
  rw [← Finset.sum_image (hg.injOn)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hf b

private theorem cube_amgm {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ (x^3 + y^3 + z^3) / 3 := by
  have h : 0 ≤ (x + y + z) * ((x-y)^2 + (x-z)^2 + (y-z)^2) := by positivity
  nlinarith only [h]

private theorem triple_bound {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 400 < p)
    {u : Fin 11 → ZMod p} (hu : ∀ i, u i ≠ 0) {i j k : Fin 11}
    (hij : ¬ Relation.ReflTransGen (supportEdge u) i j)
    (hik : ¬ Relation.ReflTransGen (supportEdge u) i k)
    (hjk : ¬ Relation.ReflTransGen (supportEdge u) j k)
    (c d e : Frequency → ℂ) (T : ℝ)
    (hc : (∑ a, ‖c a‖ ^ 3) ≤ T) (hd : (∑ a, ‖d a‖ ^ 3) ≤ T)
    (he : (∑ a, ‖e a‖ ^ 3) ≤ T) :
    (meanC (fun l => series (u i) c l * series (u j) d l * series (u k) e l)).re ≤ T := by
  classical
  rw [triple_mean]
  let R := Resonance (u i) (u j) (u k)
  obtain ⟨hi, hj, hk⟩ := resonance_projections hp hu hij hik hjk
  have h₁ := (sum_comp_le (fun a : R => a.val.1) hi (fun a => ‖c a‖ ^ 3)
    (fun a => by positivity)).trans hc
  have h₂ := (sum_comp_le (fun a : R => a.val.2.1) hj (fun a => ‖d a‖ ^ 3)
    (fun a => by positivity)).trans hd
  have h₃ := (sum_comp_le (fun a : R => a.val.2.2) hk (fun a => ‖e a‖ ^ 3)
    (fun a => by positivity)).trans he
  rw [Complex.re_sum]
  calc
    _ ≤ ∑ a : R, (‖c a.val.1‖ ^ 3 + ‖d a.val.2.1‖ ^ 3 + ‖e a.val.2.2‖ ^ 3) / 3 := by
      apply Finset.sum_le_sum
      intro a _
      apply (Complex.re_le_norm _).trans
      rw [norm_mul, norm_mul]
      exact cube_amgm (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    _ ≤ T := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith only [h₁, h₂, h₃]

end

/-! ## Independence from shortest paths to the two roots -/

private def boundedWalk {α : Type*} (r : α → α → Prop) (S : Finset α) :
    ℕ → α → Prop
  | 0, v => v ∈ S
  | n + 1, v => ∃ w, boundedWalk r S n w ∧ r w v

private theorem walk_of_reachable {α : Type*} {r : α → α → Prop} {S : Finset α}
    {s v : α} (hs : s ∈ S) (h : Relation.ReflTransGen r s v) :
    ∃ n, boundedWalk r S n v := by
  induction h with
  | refl => exact ⟨0, hs⟩
  | tail _ he ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, he⟩

private theorem support_cover {p : ℕ} [Fact p.Prime] (hp : 400 < p)
    (u : Fin 11 → ZMod p)
    (htwo : ∃ i j : Fin 11, ∀ k : Fin 11,
      Relation.ReflTransGen (supportEdge u) i k ∨
      Relation.ReflTransGen (supportEdge u) j k) :
    ∃ h : Fin 9 → Fin 11 → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
      ∀ i, (∀ j, (h i j).natAbs ≤ 378) ∧
        (Finset.univ.filter (fun j => h i j ≠ 0)).card = 2 ∧
        (∑ j, (h i j : ZMod p) * u j) = 0 := by
  classical
  obtain ⟨s, t, hst⟩ := htwo
  let S : Finset (Fin 11) := {s, t}
  have hS : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  let T : Finset (Fin 11) := Finset.univ \ S
  have hT : 9 ≤ T.card := by
    rw [show T = Finset.univ \ S from rfl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hex (v : Fin 11) : ∃ n, boundedWalk (supportEdge u) S n v := by
    rcases hst v with hv | hv
    · exact walk_of_reachable (by simp [S]) hv
    · exact walk_of_reachable (by simp [S]) hv
  let d (v : Fin 11) : ℕ := Nat.find (hex v)
  have hparent (v : T) : ∃ w, d w < d v ∧ supportEdge u v w := by
    have hv := Nat.find_spec (hex v.val)
    cases h : d v.val with
    | zero =>
      have hz : boundedWalk (supportEdge u) S 0 v.val := h ▸ hv
      exact False.elim ((Finset.mem_sdiff.mp v.property).2 hz)
    | succ n =>
      have hn : boundedWalk (supportEdge u) S (n+1) v.val := h ▸ hv
      obtain ⟨w, hw, he⟩ := hn
      refine ⟨w, ?_, supportEdge_symm u he⟩
      exact Nat.lt_succ_of_le (Nat.find_min' (hex w) hw)
  choose parent hlt he using hparent
  have hne (v : T) : v.val ≠ parent v := (he v).1
  choose a b ha hb hA hB hab using fun v : T => (he v).2
  let row (v : T) (j : Fin 11) : ℤ :=
    if j = v.val then a v else if j = parent v then b v else 0
  have hrow (v : T) : (∀ j, (row v j).natAbs ≤ 378) ∧
      (Finset.univ.filter (fun j => row v j ≠ 0)).card = 2 ∧
      (∑ j, (row v j : ZMod p) * u j) = 0 := by
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = v.val
      · simp [row, hj, hA]
      · by_cases hk : j = parent v
        · simpa only [row, ite_eq_right hj, ite_eq_left hk] using hB v
        · simp [row, hj, hk]
    · have hh : Finset.univ.filter (fun j => row v j ≠ 0) =
          {v.val, parent v} := by
        ext j
        by_cases hj : j = v.val
        · simp [row, hj, ha]
        · by_cases hk : j = parent v
          · simp [row, hk, (hne v).symm, hb]
          · simp [row, hj, hk]
      rw [hh, Finset.card_insert_of_notMem (by simpa using hne v)]
      simp
    · have hr (j : Fin 11) : (row v j : ZMod p) * u j =
          (if j = v.val then (a v : ZMod p) * u v.val else 0) +
          (if j = parent v then (b v : ZMod p) * u (parent v) else 0) := by
        by_cases hj : j = v.val
        · subst j
          simp [row, hne]
        · by_cases hk : j = parent v
          · subst j
            simp [row, (hne v).symm]
          · simp [row, hj, hk]
      simp only [hr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hab v
  have hli : LinearIndependent (ZMod p) (fun v : T => fun j => (row v j : ZMod p)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    by_contra hv
    let W := Finset.univ.filter (fun w : T => c w ≠ 0)
    have hw : W.Nonempty := ⟨v, by simp [W, hv]⟩
    obtain ⟨w, hwW, hmax⟩ := Finset.exists_max_image W (fun w => d w.val) hw
    have hwc : c w ≠ 0 := (Finset.mem_filter.mp hwW).2
    have hcoord := congrFun hc w.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single w] at hcoord
    · apply hwc
      apply (mul_eq_zero.mp hcoord).resolve_right
      simp only [row, ite_eq_left rfl]
      exact fun hz => ha w (small_cast ((hA w).trans_lt (by omega)) hz)
    · intro k _ hkw
      by_cases hk : c k = 0
      · simp [hk]
      · have hkw' : w.val ≠ k.val := fun h => hkw (Subtype.ext h.symm)
        have hwp : w.val ≠ parent k := by
          intro hh
          have hm := hmax k (by simp [W, hk])
          have hlt' := hlt k
          rw [← hh] at hlt'
          omega
        simp [row, hkw', hwp]
    · simp
  let e : Fin 9 ↪ T := (Fin.castLEEmb (by simpa using hT)).trans
    (Fintype.equivFin T).symm.toEmbedding
  exact ⟨fun i => row (e i), hli.comp e e.injective, fun i => hrow (e i)⟩

noncomputable section
open Classical

/-! ## Counting bad shifts and repeated coverage -/

private theorem gridBound (a : ℝ) (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun j : Fin d =>
      Int.fract (a + (j.val : ℝ) / (d : ℝ)) ≤ (1 : ℝ) / 20 ∨
      (19 : ℝ) / 20 ≤ Int.fract (a + (j.val : ℝ) / (d : ℝ)))).card ≤ d / 10 + 1 := by
  let lo : ℝ := (d : ℝ) * (-1 / 20) - (d : ℝ) * a
  let hi : ℝ := (d : ℝ) * (1 / 20) - (d : ℝ) * a
  let f : ℤ → Fin d := fun z => ⟨z.natMod d, Int.natMod_lt hd.ne'⟩
  refine le_trans (Finset.card_le_card_of_surjOn (s := Finset.Icc ⌈lo⌉ ⌊hi⌋) f ?_) ?_
  · intro j hj
    let x := a + (j.val : ℝ) / (d : ℝ)
    have hx : Int.fract x ≤ 1 / 20 ∨ 19 / 20 ≤ Int.fract x :=
      (Finset.mem_filter.mp hj).2
    obtain ⟨t, ht₁, ht₂⟩ : ∃ t : ℤ, -1 / 20 ≤ x - (t : ℝ) ∧ x - (t : ℝ) ≤ 1 / 20 := by
      rcases hx with h | h
      · refine ⟨⌊x⌋, ?_, h⟩
        exact le_trans (by norm_num : (-1 : ℝ) / 20 ≤ 0) (Int.fract_nonneg x)
      · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
        · push_cast
          linarith only [h, Int.fract_add_floor x]
        · push_cast
          linarith only [Int.fract_lt_one x, Int.fract_add_floor x]
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    let z : ℤ := (j.val : ℤ) - (d : ℤ) * t
    have hz : (z : ℝ) = (d : ℝ) * (x - (t : ℝ)) - (d : ℝ) * a := by
      dsimp only [z, x]
      push_cast
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hdR.ne']
      ring
    refine ⟨z, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₁ hdR.le) _
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₂ hdR.le) _
    · apply Fin.ext
      change z.natMod d = j.val
      have hjd : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      dsimp only [z, Int.natMod]
      rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hjd,
        Int.toNat_natCast]
  · rw [Int.card_Icc]
    have hgap : 10 * (⌊hi⌋ - ⌈lo⌉) ≤ (d : ℤ) := by
      have hreal : (10 : ℝ) * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ (d : ℝ) := by
        have hlen : 10 * (hi - lo) = (d : ℝ) := by
          dsimp only [hi, lo]
          ring
        linarith only [Int.floor_le hi, Int.le_ceil lo, hlen]
      exact_mod_cast hreal
    omega

private def pairTerm (v q w r : ℝ) := v * w - q * w - r * v

private theorem pair_le (I J v w q r : ℝ) (hI : I = 0 ∨ I = 1)
    (hJ : J = 0 ∨ J = 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hq : |I - v| ≤ q) (hr : |J - w| ≤ r) :
    pairTerm v q w r ≤ I * J := by
  have hq0 : 0 ≤ q := (abs_nonneg _).trans hq
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  have hsubq := (abs_sub_comm I v ▸ (le_abs_self (v - I))).trans hq
  have hsubr := (abs_sub_comm J w ▸ (le_abs_self (w - J))).trans hr
  rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl
  · unfold pairTerm
    nlinarith [mul_nonneg (show 0 ≤ q - v by linarith) hw, mul_nonneg hr0 hv]
  · unfold pairTerm
    nlinarith [mul_nonneg (show 0 ≤ q - v by linarith) hw, mul_nonneg hr0 hv]
  · unfold pairTerm
    nlinarith [mul_nonneg (show 0 ≤ r - w by linarith) hv, mul_nonneg hq0 hw]
  · unfold pairTerm
    nlinarith [mul_nonneg (sub_nonneg.mpr hv') hw, mul_nonneg hq0 hw,
      mul_nonneg hr0 hv]

private theorem two_predecessors (I J K v w y q r s : ℝ)
    (hI : I = 0 ∨ I = 1) (hJ : J = 0 ∨ J = 1) (hK : K = 0 ∨ K = 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hq : |I - v| ≤ q) (hr : |J - w| ≤ r) (hs : |K - y| ≤ s) :
    pairTerm v q w r + pairTerm v q y s - v * w * y ≤
      if I = 1 ∧ (J = 1 ∨ K = 1) then 1 else 0 := by
  have h1 := pair_le I J v w q r hI hJ hv hv' hw hw' hq hr
  have h2 := pair_le I K v y q s hI hK hv hv' hy hy' hq hs
  have hprod : 0 ≤ v * w * y := by positivity
  rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> rcases hK with rfl | rfl <;>
    norm_num at h1 h2 ⊢
  all_goals try linarith
  have hh : 0 ≤ (1 - w) * (1 - y) :=
    mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hy')
  have hu : w + y - w * y ≤ 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hu hv
  have hq0 := (abs_nonneg _).trans hq
  have hr0 := (abs_nonneg _).trans hr
  have hs0 := (abs_nonneg _).trans hs
  unfold pairTerm
  nlinarith [mul_nonneg hq0 hw, mul_nonneg hq0 hy, mul_nonneg hr0 hv, mul_nonneg hs0 hv]

private theorem anchor_repetition (I J K v w y q r s : ℝ)
    (hI : I = 0 ∨ I = 1) (hJ : J = 0 ∨ J = 1) (hK : K = 0 ∨ K = 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hq : |I - v| ≤ q) (hr : |J - w| ≤ r) (hs : |K - y| ≤ s) :
    pairTerm v q w r + pairTerm v q y s + pairTerm w r y s - v * w * y ≤
      I + J + K - (if I = 1 ∨ J = 1 ∨ K = 1 then 1 else 0) := by
  have h1 := pair_le I J v w q r hI hJ hv hv' hw hw' hq hr
  have h2 := two_predecessors K I J y v w s q r hK hI hJ hy hy' hv hv' hw hw' hs hq hr
  have he : pairTerm y s v q + pairTerm y s w r - y * v * w =
      pairTerm v q y s + pairTerm w r y s - v * w * y := by unfold pairTerm; ring
  rw [he] at h2
  rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> rcases hK with rfl | rfl <;>
    norm_num at h1 h2 ⊢ <;> linarith

private def arcBad (x : ℝ) : Prop :=
  Int.fract x ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ Int.fract x

private def badInd (x : ℝ) : ℝ := if arcBad x then 1 else 0

private theorem badInd_binary (x : ℝ) : badInd x = 0 ∨ badInd x = 1 := by
  by_cases hx : arcBad x <;> simp [badInd, hx]

private theorem sum_bad {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 0 < p)
    (a : ℝ) (v : ZMod p) (hv : v ≠ 0) :
    (∑ l : ZMod p, badInd (a + ((l * v).val : ℝ) / (p : ℝ))) ≤ (p : ℝ) / 10 + 1 := by
  let e : ZMod p ≃ Fin p := (Equiv.mulRight₀ v hv).trans
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun j => (j.val : ZMod p)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt) }
  have hs := e.sum_comp (fun j => badInd (a + (j.val : ℝ) / (p : ℝ)))
  change (∑ l : ZMod p, badInd (a + ((l * v).val : ℝ) / (p : ℝ))) = _ at hs
  rw [hs]
  unfold badInd
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hb := gridBound a p hp
  have hR : (((Finset.univ.filter (fun j : Fin p =>
      arcBad (a + (j.val : ℝ) / (p : ℝ)))).card : ℕ) : ℝ) ≤ ((p / 10 + 1 : ℕ) : ℝ) := by
    unfold arcBad
    exact_mod_cast hb
  refine hR.trans ?_
  push_cast
  apply add_le_add_left
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr
  exact_mod_cast Nat.div_mul_le_self p 10

private theorem weighted_count {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 0 < p)
    (u : Fin 11 → ZMod p) (z : Fin 11 → ℝ) (hu : ∀ i, u i ≠ 0)
    (v q : Fin 11 → ZMod p → ℝ)
    (hv : ∀ i l, 0 ≤ v i l ∧ v i l ≤ 1)
    (hq : ∀ i l, |badInd (z i + ((l * u i).val : ℝ) / (p : ℝ)) - v i l| ≤ q i l)
    (hpair : ∀ i j, (¬ Relation.ReflTransGen (supportEdge u) i j) →
      17 / 1900 * (p : ℝ) ≤ ∑ l : ZMod p, pairTerm (v i l) (q i l) (v j l) (q j l))
    (htrip : ∀ i j k, (¬ Relation.ReflTransGen (supportEdge u) i j) →
      (¬ Relation.ReflTransGen (supportEdge u) i k) →
      (¬ Relation.ReflTransGen (supportEdge u) j k) →
      (∑ l : ZMod p, v i l * v j l * v k l) ≤ 31 / 4000 * (p : ℝ))
    {a b c : Fin 11}
    (hab : ¬ Relation.ReflTransGen (supportEdge u) a b)
    (hac : ¬ Relation.ReflTransGen (supportEdge u) a c)
    (hbc : ¬ Relation.ReflTransGen (supportEdge u) b c) :
    let good : Finset (ZMod p) := Finset.univ.filter fun l =>
      ∀ i, (1 : ℝ) / 20 < min (Int.fract (z i + ((l * u i).val : ℝ) / (p : ℝ)))
        (1 - Int.fract (z i + ((l * u i).val : ℝ) / (p : ℝ)))
    1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ) := by
  classical
  intro good
  let I (i : Fin 11) (l : ZMod p) := badInd (z i + ((l * u i).val : ℝ) / (p : ℝ))
  let S : Finset (Fin 11) := {a, b, c}
  let T : Finset (Fin 11) := Finset.univ \ S
  have hab' : a ≠ b := fun h => hab (h ▸ Relation.ReflTransGen.refl)
  have hac' : a ≠ c := fun h => hac (h ▸ Relation.ReflTransGen.refl)
  have hbc' : b ≠ c := fun h => hbc (h ▸ Relation.ReflTransGen.refl)
  have hS : S.card = 3 := by
    simp [S, Finset.card_insert_of_notMem, hab', hac', hbc']
  have hT : T.card = 8 := by
    simp [T, Finset.card_sdiff, hS]
  obtain ⟨j, k, hj, hk, hij, hik, hjk⟩ :
      ∃ j k : Fin 11 → Fin 11, (∀ i, j i ∈ S) ∧ (∀ i, k i ∈ S) ∧
        (∀ i, ¬ Relation.ReflTransGen (supportEdge u) i (j i)) ∧
        (∀ i, ¬ Relation.ReflTransGen (supportEdge u) i (k i)) ∧
        (∀ i, ¬ Relation.ReflTransGen (supportEdge u) (j i) (k i)) := by
    have hh := cross_anchors hab hac hbc
    choose j hj k hk hij hik hjk using hh
    exact ⟨j, k, hj, hk, hij, hik, hjk⟩
  let P (i j : Fin 11) (l : ZMod p) := pairTerm (v i l) (q i l) (v j l) (q j l)
  let A (l : ZMod p) := P a b l + P a c l + P b c l - v a l * v b l * v c l
  let B (i : Fin 11) (l : ZMod p) := P i (j i) l + P i (k i) l - v i l * v (j i) l * v (k i) l
  have hA : 401 / 4000 * (p : ℝ) ≤ (∑ l, A l) + (8 : ℝ) *
      ((2 * (17 / 1900) - 31 / 4000) * (p : ℝ)) := by
    simp only [A, P, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith only [hpair a b hab, hpair a c hac, hpair b c hbc, htrip a b c hab hac hbc,
      show (0 : ℝ) ≤ p by positivity]
  have hB (i : Fin 11) :
      (2 * (17 / 1900) - 31 / 4000) * (p : ℝ) ≤ ∑ l, B i l := by
    simp only [B, P, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith only [hpair i (j i) (hij i), hpair i (k i) (hik i),
      htrip i (j i) (k i) (hij i) (hik i) (hjk i)]
  have hlow : 401 / 4000 * (p : ℝ) ≤ ∑ l, (A l + ∑ i ∈ T, B i l) := by
    have ht := Finset.sum_le_sum (s := T) (fun i _ => hB i)
    simp only [Finset.sum_const, hT, nsmul_eq_mul] at ht
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := T)]
    linarith only [hA, ht]
  have hgood (l : ZMod p) : l ∈ good ↔ ∀ i, I i l ≠ 1 := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, I]
    apply forall_congr'
    intro i
    rw [lt_min_iff]
    unfold badInd arcBad
    split_ifs with h
    · constructor
      · intro ht
        rcases h with h | h
        · exact False.elim ((not_lt_of_ge h) ht.1)
        · exfalso
          linarith only [h, ht.2]
      · intro he
        exact False.elim (he rfl)
    · constructor
      · intro _
        norm_num
      · intro _
        push Not at h
        exact ⟨h.1, by linarith only [h.2]⟩
  have pointwise (l : ZMod p) : A l + (∑ i ∈ T, B i l) ≤
      (∑ i, I i l) - (if l ∈ good then 0 else 1) := by
    let H : Prop := I a l = 1 ∨ I b l = 1 ∨ I c l = 1
    have hb0 (i : Fin 11) : I i l = 0 ∨ I i l = 1 := badInd_binary _
    have ha0 : A l ≤ I a l + I b l + I c l - (if H then 1 else 0) :=
      anchor_repetition _ _ _ _ _ _ _ _ _ (hb0 a) (hb0 b) (hb0 c)
        (hv a l).1 (hv a l).2 (hv b l).1 (hv b l).2 (hv c l).1 (hv c l).2
        (hq a l) (hq b l) (hq c l)
    have hb1 (i : Fin 11) : B i l ≤
        if I i l = 1 ∧ (I (j i) l = 1 ∨ I (k i) l = 1) then 1 else 0 :=
      two_predecessors _ _ _ _ _ _ _ _ _ (hb0 i) (hb0 (j i)) (hb0 (k i))
        (hv i l).1 (hv i l).2 (hv (j i) l).1 (hv (j i) l).2
        (hv (k i) l).1 (hv (k i) l).2 (hq i l) (hq (j i) l) (hq (k i) l)
    have hsplit : (∑ i, I i l) = (∑ i ∈ T, I i l) + (I a l + I b l + I c l) := by
      have hh := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
        (Finset.subset_univ S) (f := fun i => I i l)
      change (∑ i ∈ T, I i l) + (∑ i ∈ S, I i l) = _ at hh
      have he : (∑ i ∈ S, I i l) = I a l + I b l + I c l := by
        simp [S, Finset.sum_insert, hab', hac', hbc', add_assoc]
      rwa [he, eq_comm] at hh
    rw [hsplit]
    by_cases hh : H
    · have hn : l ∉ good := by
        intro hg
        have hg' := (hgood l).mp hg
        rcases hh with hh | hh | hh
        · exact hg' a hh
        · exact hg' b hh
        · exact hg' c hh
      have he : (∑ i ∈ T, B i l) ≤ ∑ i ∈ T, I i l := by
        apply Finset.sum_le_sum
        intro i _
        specialize hb1 i
        rcases hb0 i with hi | hi
        · simpa [hi] using hb1
        · rw [hi]
          exact hb1.trans (by split_ifs <;> norm_num)
      simp only [ite_eq_left hh] at ha0
      simp only [ite_eq_right hn]
      linarith only [ha0, he]
    · have hh' (i : Fin 11) (hi : i ∈ S) : I i l ≠ 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact fun he => hh (Or.inl he)
        · exact fun he => hh (Or.inr (Or.inl he))
        · exact fun he => hh (Or.inr (Or.inr he))
      have hba : (∑ i ∈ T, B i l) ≤ 0 := by
        rw [← Finset.sum_const_zero (s := T)]
        apply Finset.sum_le_sum
        intro i _
        simpa [hh' _ (hj i), hh' _ (hk i)] using hb1 i
      have hI0 (i : Fin 11) : 0 ≤ I i l := by rcases hb0 i with he | he <;> simp [he]
      have hIt : (if l ∈ good then (0 : ℝ) else 1) ≤ ∑ i ∈ T, I i l := by
        split_ifs with hg
        · exact Finset.sum_nonneg (fun i _ => hI0 i)
        · have he : ∃ i, I i l = 1 := by
            by_contra h
            exact hg ((hgood l).mpr fun i hi => h ⟨i, hi⟩)
          obtain ⟨i, hi⟩ := he
          have hiT : i ∈ T := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun his => hh' i his hi⟩
          rw [← hi]
          exact Finset.single_le_sum (fun i _ => hI0 i) hiT
      simp only [ite_eq_right hh] at ha0
      linarith only [ha0, hba, hIt]
  have hhigh := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p)))
    (fun l _ => pointwise l)
  have hsum : (∑ l : ZMod p, ∑ i : Fin 11, I i l) ≤ 11 * ((p : ℝ) / 10 + 1) := by
    rw [Finset.sum_comm]
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 11)))
      (fun i _ => sum_bad hp (z i) (u i) (hu i))
    simpa only [I, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using ht
  have hcomp : (∑ l : ZMod p, (if l ∈ good then (0 : ℝ) else 1)) =
      (p : ℝ) - good.card := by
    have hflip (l : ZMod p) : (if l ∈ good then (0 : ℝ) else 1) =
        if l ∉ good then 1 else 0 := by by_cases hl : l ∈ good <;> simp [hl]
    simp only [hflip]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun l => l ∉ good) = Finset.univ \ good := by
      ext l
      simp
    rw [he, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, ZMod.card, Nat.cast_sub]
    simpa only [Finset.card_univ, ZMod.card] using Finset.card_le_card (Finset.subset_univ good)
  rw [Finset.sum_sub_distrib, hcomp] at hhigh
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  apply (le_div_iff₀ hpr).mpr
  rw [sub_mul, div_mul_cancel₀ _ hpr.ne']
  linarith only [hlow, hhigh, hsum]

private def meanR {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := (∑ l, f l) / p

private theorem meanR_re {p : ℕ} [NeZero p] {f : ZMod p → ℝ} {g : ZMod p → ℂ}
    (h : ∀ l, (f l : ℂ) = g l) : meanR f = (meanC g).re := by
  have he : (meanR f : ℂ) = meanC g := by
    simp only [meanR, meanC, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, h]
  exact congrArg Complex.re he

private theorem weighted_from_polynomials {p : ℕ} [Fact p.Prime] [NeZero p] (hp : 400 < p)
    (u : Fin 11 → ZMod p) (z : Fin 11 → ℝ) (hu : ∀ i, u i ≠ 0)
    (v q : Fin 11 → ZMod p → ℝ) (cv cq : Fin 11 → Frequency → ℂ)
    (hv : ∀ i l, 0 ≤ v i l ∧ v i l ≤ 1)
    (hq : ∀ i l, |badInd (z i + ((l * u i).val : ℝ) / (p : ℝ)) - v i l| ≤ q i l)
    (hcv : ∀ i l, (v i l : ℂ) = series (u i) (cv i) l)
    (hcq : ∀ i l, (q i l : ℂ) = series (u i) (cq i) l)
    (hv0 : ∀ i, cv i ⟨0, by decide⟩ = 1 / 10)
    (hq0 : ∀ i, cq i ⟨0, by decide⟩ = 1 / 190)
    (hsize : ∀ i, (∑ a, ‖cv i a‖ ^ 3) ≤ 31 / 4000)
    {a b c : Fin 11}
    (hab : ¬ Relation.ReflTransGen (supportEdge u) a b)
    (hac : ¬ Relation.ReflTransGen (supportEdge u) a c)
    (hbc : ¬ Relation.ReflTransGen (supportEdge u) b c) :
    let good : Finset (ZMod p) := Finset.univ.filter fun l =>
      ∀ i, (1 : ℝ) / 20 < min (Int.fract (z i + ((l * u i).val : ℝ) / (p : ℝ)))
        (1 - Int.fract (z i + ((l * u i).val : ℝ) / (p : ℝ)))
    1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ) := by
  classical
  have hpR : (0 : ℝ) < p := by positivity
  refine weighted_count (by omega) u z hu v q hv hq ?_ ?_ hab hac hbc
  · intro i j hij
    have h₁ := pair_mean hp hu hij (cv i) (cv j)
    have h₂ := pair_mean hp hu hij (cq i) (cv j)
    have h₃ := pair_mean hp hu hij (cv i) (cq j)
    dsimp only at h₁ h₂ h₃
    rw [hv0, hv0] at h₁
    rw [hq0, hv0] at h₂
    rw [hv0, hq0] at h₃
    have hP : meanR (fun l => pairTerm (v i l) (q i l) (v j l) (q j l)) = 17 / 1900 := by
      have h4 : meanR (fun l => v i l * v j l) =
          (meanC (fun l => series (u i) (cv i) l * series (u j) (cv j) l)).re :=
        meanR_re (fun l => by rw [Complex.ofReal_mul, hcv, hcv])
      have h5 : meanR (fun l => q i l * v j l) =
          (meanC (fun l => series (u i) (cq i) l * series (u j) (cv j) l)).re :=
        meanR_re (fun l => by rw [Complex.ofReal_mul, hcq, hcv])
      have h6 : meanR (fun l => v i l * q j l) =
          (meanC (fun l => series (u i) (cv i) l * series (u j) (cq j) l)).re :=
        meanR_re (fun l => by rw [Complex.ofReal_mul, hcv, hcq])
      rw [h₁] at h4
      rw [h₂] at h5
      rw [h₃] at h6
      norm_num [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul] at h4 h5 h6
      simp only [meanR, pairTerm, Finset.sum_sub_distrib, sub_div] at h4 h5 h6 ⊢
      have he : (∑ l : ZMod p, q j l * v i l) = ∑ l : ZMod p, v i l * q j l :=
        Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [he]
      linarith only [h4, h5, h6]
    exact (le_div_iff₀ hpR).mp hP.ge
  · intro i j k hij hik hjk
    have hh := triple_bound hp hu hij hik hjk (cv i) (cv j) (cv k)
      (31/4000) (hsize i) (hsize j) (hsize k)
    have he : meanR (fun l => v i l * v j l * v k l) =
        (meanC (fun l => series (u i) (cv i) l * series (u j) (cv j) l *
          series (u k) (cv k) l)).re :=
      meanR_re (fun l => by simp only [Complex.ofReal_mul, hcv])
    exact (div_le_iff₀ hpR).mp (he.trans_le hh)

private theorem good_nonempty_from_bound {p n : ℕ} (hp : 379 ^ 2 ≤ p)
    (h : 1 / 4000 - 11 / (p : ℝ) ≤ (n : ℝ) / (p : ℝ)) : n ≠ 0 := by
  intro hn
  rw [hn, Nat.cast_zero, zero_div] at h
  have hb : (143641 : ℝ) ≤ p := by exact_mod_cast hp
  have hpR : 0 < (p : ℝ) := by linarith only [hb]
  have he : (1 : ℝ) / 4000 ≤ 11 / (p : ℝ) := sub_nonpos.mp h
  have hh : (1 : ℝ) / 4000 * (p : ℝ) ≤ 11 := (le_div_iff₀ hpR).mp he
  linarith only [hh, hb]

private theorem TwoSupportRelationComponents.ofClosedArcCertificate
    (certificate : ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (_ : 400 < p)
      (w : ZMod p) (_ : w ≠ 0) (a : ℝ),
      ∃ (V Q : ZMod p → ℝ) (c d : Frequency → ℂ),
        (∀ l, 0 ≤ V l ∧ V l ≤ 1) ∧
        (∀ l, |badInd (a + ((l * w).val : ℝ) / (p : ℝ)) - V l| ≤ Q l) ∧
        (∀ l, (V l : ℂ) = series w c l) ∧ (∀ l, (Q l : ℂ) = series w d l) ∧
        c ⟨0, by decide⟩ = 1 / 10 ∧ d ⟨0, by decide⟩ = 1 / 190 ∧
        (∑ k, ‖c k‖ ^ 3) ≤ 31 / 4000) : (by
  classical
  exact ∀ (p : ℕ), p.Prime → ∀ (hp : 400 < p),
    letI : NeZero p := ⟨by omega⟩
    ∀ (u : Fin 11 → ZMod p) (z : Fin 11 → ℝ), (∀ i, u i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let good : Finset (ZMod p) := Finset.univ.filter (fun l =>
      ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
    let edge : Fin 11 → Fin 11 → Prop := fun i j =>
      i ≠ j ∧ ∃ (a b : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ 378 ∧
        b.natAbs ≤ 378 ∧ (a : ZMod p) * u i + (b : ZMod p) * u j = 0
    let two : Prop := ∃ i j : Fin 11, ∀ k : Fin 11,
      Relation.ReflTransGen edge i k ∨ Relation.ReflTransGen edge j k
    let short : Prop := ∃ h : Fin 9 → Fin 11 → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
      ∀ i, (∀ j, (h i j).natAbs ≤ 378) ∧
        (Finset.univ.filter (fun j => h i j ≠ 0)).card = 2 ∧
        (∑ j, (h i j : ZMod p) * u j) = 0
    (good.card = 0 → two ∧ short) ∧
    (¬ two → 379 ^ 2 ≤ p ∧
      1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ))) := by
  classical
  intro p hpPrime hp
  let instPrime : Fact p.Prime := ⟨hpPrime⟩
  intro u z hu ρ good edge two short
  have hb : ∀ i j, (¬ Relation.ReflTransGen (supportEdge u) i j) →
      379 ^ 2 ≤ p := by
    intro i j hij
    exact frequency_box hp u hu (i := i) (j := j)
      (fun h => hij (h ▸ Relation.ReflTransGen.refl))
      (fun h => hij (Relation.ReflTransGen.single h))
  have hthree (hn : ¬ two) :
      379 ^ 2 ≤ p ∧ 1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ) := by
    obtain ⟨a, b, c, hab, hac, hbc⟩ := three_components u hn
    have hcert (i : Fin 11) := certificate p hp (u i) (hu i) (z i)
    choose V Q cv cq hv hq hcv hcq hv0 hq0 hsize using hcert
    exact ⟨hb a b hab, weighted_from_polynomials hp u z hu V Q cv cq hv hq hcv hcq
      hv0 hq0 hsize hab hac hbc⟩
  constructor
  · intro hg
    have ht : two := by
      by_contra hn
      obtain ⟨hlarge, hh⟩ := hthree hn
      exact good_nonempty_from_bound hlarge hh hg
    exact ⟨ht, support_cover hp u ht⟩
  · exact hthree

end


/-! ## Pointwise bounds for the closed arc polynomials -/

private theorem cotDiff {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    Real.cot a - Real.cot b = Real.sin (b - a) / (Real.sin a * Real.sin b) := by
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
  have hsb := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
  field_simp [hsa.ne', hsb.ne']

private theorem cotDiff_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    0 ≤ Real.cot a - Real.cot b := by
  rw [cotDiff ha hab hb]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab) (by linarith))
    (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)).le
      (Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb).le)

private theorem cot_trapezoid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    Real.cot a - Real.cot b ≤ (b - a) *
      ((Real.sin a)⁻¹ ^ 2 + (Real.sin b)⁻¹ ^ 2) / 2 := by
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
  have hsb := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb
  rw [cotDiff ha hab hb]
  calc
    _ ≤ (b - a) / (Real.sin a * Real.sin b) :=
      div_le_div_of_nonneg_right (Real.sin_le (sub_nonneg.mpr hab)) (by positivity)
    _ = (b - a) * ((Real.sin a)⁻¹ * (Real.sin b)⁻¹) := by
      rw [div_eq_mul_inv, mul_inv]
    _ ≤ _ := by
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
      linarith [sq_nonneg ((Real.sin a)⁻¹ - (Real.sin b)⁻¹)]

private theorem cot_midpoint {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    (b - a) * (Real.sin ((a + b) / 2))⁻¹ ^ 2 ≤ Real.cot a - Real.cot b := by
  let m := (a + b) / 2
  let t := (b - a) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have htπ : t < Real.pi / 2 := by dsimp [t]; linarith
  have hm : 0 < Real.sin m :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [m]; linarith) (by dsimp [m]; linarith)
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
  have hsb := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb
  have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩
  have hts : t * Real.cos t ≤ Real.sin t := by
    apply (le_div_iff₀ hct).mp
    simpa [Real.tan_eq_sin_div_cos] using Real.le_tan ht0 htπ
  have hcomp : Real.sin a * Real.sin b ≤ Real.sin m ^ 2 * Real.cos t ^ 2 := by
    rw [show a = m - t by dsimp [m, t]; ring, show b = m + t by dsimp [m, t]; ring,
      Real.sin_sub, Real.sin_add]
    nlinarith [mul_self_nonneg (Real.cos m * Real.sin t)]
  have hstep : (b - a) * Real.sin a * Real.sin b ≤
      Real.sin (b - a) * Real.sin m ^ 2 := by
    calc
      _ ≤ (b - a) * (Real.sin m ^ 2 * Real.cos t ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hcomp (sub_nonneg.mpr hab)
      _ = 2 * Real.cos t * (t * Real.cos t) * Real.sin m ^ 2 := by
        dsimp only [t]; ring
      _ ≤ 2 * Real.cos t * Real.sin t * Real.sin m ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts (by positivity)) (sq_nonneg _)
      _ = _ := by rw [show b - a = 2 * t by dsimp [t]; ring, Real.sin_two_mul]; ring
  rw [cotDiff ha hab hb]
  change (b - a) * (Real.sin m)⁻¹ ^ 2 ≤ _
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (mul_pos hsa hsb)]
  simpa only [mul_assoc] using hstep

private theorem sum_step_sub {R : Type*} [AddCommGroup R] (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ range n, (f j - f (j + 1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; abel

private theorem cot_grid_lower {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (m : ℕ) (hb : a + ((m : ℝ) + 1) * h < Real.pi) :
    h * (∑ j ∈ range m, (Real.sin (a + ((j : ℝ) + 1) * h))⁻¹ ^ 2) ≤
      Real.cot a - Real.cot (a + ((m : ℝ) + 1) * h) := by
  let x (j : ℕ) := a + (j : ℝ) * h
  let f (j : ℕ) := (Real.sin (x j))⁻¹ ^ 2
  let y (j : ℕ) := a + ((j : ℝ) + 1 / 2) * h
  have hy0 (j : ℕ) : 0 < y j := by dsimp [y]; positivity
  have hylt (j : ℕ) (hj : j ≤ m) : y j < Real.pi := by
    apply lt_of_le_of_lt _ hb
    have hr : (j : ℝ) ≤ m := by exact_mod_cast hj
    dsimp [y]
    nlinarith
  have hY (j : ℕ) (hj : j ∈ range m) :
      h * f (j + 1) ≤ Real.cot (y j) - Real.cot (y (j + 1)) := by
    have hle : y j ≤ y (j + 1) := by simp [y, Nat.cast_add]; nlinarith
    have hh' := cot_midpoint (hy0 j) hle (hylt (j + 1) (mem_range.mp hj))
    have he : y (j + 1) - y j = h := by simp [y, Nat.cast_add]; ring
    have hx : (y j + y (j + 1)) / 2 = x (j + 1) := by
      simp [y, x, Nat.cast_add]; ring
    rw [he, hx] at hh'
    exact hh'
  have hm := Finset.sum_le_sum hY
  rw [sum_step_sub, ← Finset.mul_sum] at hm
  have hstart := cotDiff_nonneg ha (show a ≤ y 0 by simp [y, hh]) (hylt 0 (Nat.zero_le m))
  have hend := cotDiff_nonneg (hy0 m)
    (show y m ≤ a + ((m : ℝ) + 1) * h by dsimp [y]; nlinarith) hb
  have hf : Real.cot (y 0) - Real.cot (y m) ≤
      Real.cot a - Real.cot (a + ((m : ℝ) + 1) * h) := by
    linarith only [hstart, hend]
  dsimp only [f, x] at hm
  simp only [Nat.cast_add, Nat.cast_one] at hm
  exact le_trans hm hf

private theorem cot_grid_upper {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (m : ℕ) (hb : a + ((m : ℝ) + 1) * h < Real.pi) :
    Real.cot a - Real.cot (a + ((m : ℝ) + 1) * h) ≤
      h * ((∑ j ∈ range m, (Real.sin (a + ((j : ℝ) + 1) * h))⁻¹ ^ 2) +
        ((Real.sin a)⁻¹ ^ 2 +
          (Real.sin (a + ((m : ℝ) + 1) * h))⁻¹ ^ 2) / 2) := by
  let x (j : ℕ) := a + (j : ℝ) * h
  let f (j : ℕ) := (Real.sin (x j))⁻¹ ^ 2
  have hX (j : ℕ) (hj : j ≤ m + 1) : x j < Real.pi := by
    apply lt_of_le_of_lt _ hb
    dsimp [x]
    gcongr
    exact_mod_cast (show j ≤ m + 1 from hj)
  have h0 (j : ℕ) : 0 < x j := by
    dsimp [x]
    positivity
  have hmono : Monotone x := fun i j hij => by
    dsimp [x]
    gcongr
  have hT (j : ℕ) (hj : j ∈ range (m + 1)) :
      Real.cot (x j) - Real.cot (x (j + 1)) ≤ h * ((f j + f (j + 1)) / 2) := by
    have hh' := cot_trapezoid (h0 j) (hmono (Nat.le_succ j))
      (hX (j + 1) (mem_range.mp hj))
    have he : x (j + 1) - x j = h := by simp [x, Nat.cast_add]; ring
    rw [he, mul_div_assoc] at hh'
    exact hh'
  have hsum := Finset.sum_le_sum hT
  rw [sum_step_sub] at hsum
  have havg : ∑ j ∈ range (m + 1), (f j + f (j + 1)) / 2 =
      (∑ j ∈ range m, f (j + 1)) + (f 0 + f (m + 1)) / 2 := by
    simp_rw [add_div, sum_add_distrib, ← sum_div]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    ring
  rw [← Finset.mul_sum, havg] at hsum
  simpa [x, f, Nat.cast_add] using hsum


private theorem cot_grid {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h)
    (m : ℕ) (hb : a + ((m : ℝ) + 1) * h < Real.pi) :
    h * (∑ j ∈ range m, (Real.sin (a + ((j : ℝ) + 1) * h))⁻¹ ^ 2) ≤
      Real.cot a - Real.cot (a + ((m : ℝ) + 1) * h) ∧
    Real.cot a - Real.cot (a + ((m : ℝ) + 1) * h) ≤
      h * ((∑ j ∈ range m, (Real.sin (a + ((j : ℝ) + 1) * h))⁻¹ ^ 2) +
        ((Real.sin a)⁻¹ ^ 2 +
          (Real.sin (a + ((m : ℝ) + 1) * h))⁻¹ ^ 2) / 2) :=
  ⟨cot_grid_lower ha hh m hb, cot_grid_upper ha hh m hb⟩

noncomputable section

/-- Standard additive character `e(x) = exp(2 * pi * i * x)`. -/
private def ePhase (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

private lemma ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  unfold ePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_ePhase (x : ℝ) : conj (ePhase x) = ePhase (-x) := by
  unfold ePhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

private lemma norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma ePhase_int (m : ℤ) : ePhase (m : ℝ) = 1 := by
  unfold ePhase
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma ePhase_add_int (x : ℝ) (m : ℤ) : ePhase (x + (m : ℝ)) = ePhase x := by
  rw [ePhase_add, ePhase_int, mul_one]

private lemma continuous_ePhase : Continuous ePhase := by
  unfold ePhase
  fun_prop

/- The Fejér expansion uses the finite geometric-sum argument from the local
   `SawtoothVaaler.lean` development. -/

/-- Fejér kernel of order `m`: `K_m(x) = (1/m) * |∑_{j=0}^{m-1} e(j x)|²`. -/
private def fejerK (m : ℕ) (x : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ‖∑ j ∈ range m, ePhase ((j : ℝ) * x)‖ ^ 2

private lemma fejerK_nonneg (m : ℕ) (x : ℝ) : 0 ≤ fejerK m x := by
  unfold fejerK; positivity

private lemma fejerK_add_int (m : ℕ) (x : ℝ) (k : ℤ) : fejerK m (x + (k : ℝ)) = fejerK m x := by
  unfold fejerK
  have h : ∑ j ∈ range m, ePhase ((j : ℝ) * (x + (k : ℝ))) = ∑ j ∈ range m, ePhase ((j : ℝ) * x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (j : ℝ) * (x + (k : ℝ)) = (j : ℝ) * x + (((j : ℤ) * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [heq, ePhase_add_int]
  rw [h]

private lemma norm_ePhase_sub_one_eq_two_abs_sin (t : ℝ) :
    ‖ePhase t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hf : ePhase t - 1 = ePhase (t / 2) * (ePhase (t / 2) - ePhase (-(t / 2))) := by
    rw [mul_sub, ← ePhase_add, ← ePhase_add]
    have h1 : t / 2 + t / 2 = t := by ring
    have h2 : t / 2 + -(t / 2) = 0 := by ring
    rw [h1, h2, ePhase_zero]
  rw [hf, norm_mul, norm_ePhase, one_mul]
  have hdiff : ePhase (t / 2) - ePhase (-(t / 2)) =
      (2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    unfold ePhase
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((t / 2 : ℝ) : ℂ) =
        ((Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hb : 2 * (Real.pi : ℂ) * Complex.I * ((-(t / 2) : ℝ) : ℂ) =
        ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [← Complex.ofReal_sin]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private lemma fejerK_eq_sin_sq {m : ℕ} (_hm : 1 ≤ m) {x : ℝ} (hsin : Real.sin (Real.pi * x) ≠ 0) :
    fejerK m x = (1 / (m : ℝ)) * (Real.sin (Real.pi * (m : ℝ) * x) / Real.sin (Real.pi * x)) ^ 2 := by
  unfold fejerK
  have hz1 : ePhase x - 1 ≠ 0 := by
    intro h
    have hn := norm_ePhase_sub_one_eq_two_abs_sin x
    rw [h, norm_zero] at hn
    exact hsin (abs_eq_zero.mp (by linarith))
  have hpow : ∀ j : ℕ, ePhase ((j : ℝ) * x) = ePhase x ^ j := by
    intro j
    induction j with
    | zero => simp [ePhase_zero]
    | succ j ih =>
      rw [pow_succ, ← ih, ← ePhase_add]
      congr 1; push_cast; ring
  have hgeom : (∑ j ∈ range m, ePhase ((j : ℝ) * x)) * (ePhase x - 1) = ePhase ((m : ℝ) * x) - 1 := by
    simp_rw [hpow]
    rw [geom_sum_mul (ePhase x) m, ← hpow m]
  have hnorm : ‖∑ j ∈ range m, ePhase ((j : ℝ) * x)‖ =
      |Real.sin (Real.pi * (m : ℝ) * x)| / |Real.sin (Real.pi * x)| := by
    have hmul := congrArg norm hgeom
    rw [norm_mul, norm_ePhase_sub_one_eq_two_abs_sin, norm_ePhase_sub_one_eq_two_abs_sin] at hmul
    have hsin_pos : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hsin
    rw [eq_div_iff hsin_pos.ne']
    have hmul' : Real.pi * ((m : ℝ) * x) = Real.pi * (m : ℝ) * x := by ring
    rw [hmul'] at hmul
    linarith
  rw [hnorm, div_pow, sq_abs, sq_abs, ← div_pow]

/-- Exact Fourier expansion of the Fejér kernel `K_m`. -/
private lemma fejerK_eq_fourier {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (fejerK m x : ℂ) =
      ∑ h ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        ((1 - |(h : ℝ)| / (m : ℝ) : ℝ) : ℂ) * ePhase ((h : ℝ) * x) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold fejerK
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  have hprod : (∑ j ∈ range m, ePhase ((j : ℝ) * x)) *
      (∑ k ∈ range m, conj (ePhase ((k : ℝ) * x))) =
      ∑ p ∈ range m ×ˢ range m, ePhase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_ePhase, ← ePhase_add]; congr 1; push_cast; ring
  rw [hprod]
  -- Group pairs `(j, k)` by `h = j - k ∈ [-(m-1), m-1]`
  have hmaps : ∀ p ∈ range m ×ˢ range m,
      ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := by
    intro p hp
    have h1 := mem_range.mp (mem_product.mp hp).1
    have h2 := mem_range.mp (mem_product.mp hp).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh_bd := mem_Icc.mp hh
  have hfiber :
      ∑ p ∈ (range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        ePhase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
      ((((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℕ) : ℂ) *
        ePhase ((h : ℝ) * x) := by
    have hcongr : ∀ p ∈ (range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        ePhase ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) = ePhase ((h : ℝ) * x) := by
      intro p hp; rw [(mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  -- Count of pairs `(j, k) ∈ [0, m)^2` with `j - k = h` is `m - |h|`
  have hcard :
      ((((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℕ) : ℝ) =
      (m : ℝ) - |(h : ℝ)| := by
    by_cases h0 : 0 ≤ h
    · let a : ℕ := h.toNat
      have ha : (a : ℤ) = h := Int.toNat_of_nonneg h0
      have ham : a < m := by omega
      have hbij : ((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
          (range (m - a)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂
          ext <;> omega
        · intro k hk
          rw [mem_range] at hk
          refine ⟨(k + a, k), ?_, rfl⟩
          simp only [mem_filter, mem_product, mem_range]
          omega
      rw [hbij, card_range, Nat.cast_sub ham.le]
      have haR : (a : ℝ) = |(h : ℝ)| := by
        rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast ha
      rw [haR]
    · push Not at h0
      let a : ℕ := (-h).toNat
      have ha : (a : ℤ) = -h := Int.toNat_of_nonneg (by omega)
      have ham : a < m := by omega
      have hbij : ((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card =
          (range (m - a)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [mem_filter, mem_product, mem_range] at hp₁ hp₂
          ext <;> omega
        · intro j hj
          rw [mem_range] at hj
          refine ⟨(j, j + a), ?_, rfl⟩
          simp only [mem_filter, mem_product, mem_range]
          omega
      rw [hbij, card_range, Nat.cast_sub ham.le]
      have haR : (a : ℝ) = |(h : ℝ)| := by
        rw [abs_of_neg (by exact_mod_cast h0)]; exact_mod_cast ha
      rw [haR]
  have hcast :
      ((((range m ×ˢ range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℕ) : ℂ) =
      (((m : ℝ) - |(h : ℝ)| : ℝ) : ℂ) := by exact_mod_cast hcard
  rw [hcast, ← mul_assoc]
  congr 1
  have hdiv : (1 : ℝ) - |(h : ℝ)| / (m : ℝ) = ((m : ℝ) - |(h : ℝ)|) / (m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [hdiv]
  push_cast
  field_simp [hm_ne]

private lemma fejerK_continuous (m : ℕ) : Continuous (fejerK m) := by
  unfold fejerK
  have hsum : Continuous (fun x : ℝ => ∑ j ∈ range m, ePhase ((j : ℝ) * x)) := by
    induction m with
    | zero => simpa using continuous_const
    | succ k ih =>
      have heq : (fun x : ℝ => ∑ j ∈ range (k + 1), ePhase ((j : ℝ) * x)) =
          fun x => (∑ j ∈ range k, ePhase ((j : ℝ) * x)) + ePhase ((k : ℝ) * x) := by
        ext x; exact Finset.sum_range_succ _ _
      rw [heq]
      exact ih.add (continuous_ePhase.comp (continuous_const.mul continuous_id))
  exact continuous_const.mul (hsum.norm.pow 2)

private def trapez {R : Type*} [Field R] (f : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range n, (f j + f (j + 1)) / 2

private theorem trapez_succ {R : Type*} [Field R] [CharZero R] (f : ℕ → R) (n : ℕ) :
    trapez f (n+1) = (∑ j ∈ range n, f (j + 1)) + (f 0 + f (n+1)) / 2 := by
  unfold trapez
  simp_rw [add_div, sum_add_distrib, ← sum_div]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  ring

private theorem trapez_powers (q : ℂ) (n : ℕ) :
    trapez (fun j => q ^ j) n * (q - 1) = (q + 1) * (q ^ n - 1) / 2 := by
  have h (j : ℕ) : (q ^ j + q ^ (j+1)) / 2 = ((q + 1) / 2) * q ^ j := by
    rw [pow_succ]
    ring
  simp only [trapez, h, ← Finset.mul_sum, mul_assoc, geom_sum_mul]
  ring

private theorem phase_nat_pow (x : ℝ) (n : ℕ) : ePhase x ^ n = ePhase ((n : ℝ) * x) := by
  induction n with
  | zero => simp [ePhase_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← ePhase_add]
    congr 1
    push_cast
    ring

private theorem phase_parts (x : ℝ) :
    (ePhase x).re = Real.cos (2 * Real.pi * x) ∧
    (ePhase x).im = Real.sin (2 * Real.pi * x) := by
  unfold ePhase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private theorem phase_half (x : ℝ) :
    ePhase x + 1 = ePhase (x / 2) * (2 * (Real.cos (Real.pi * x) : ℂ)) ∧
    ePhase x - 1 = ePhase (x / 2) * (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
  have h₁ : ePhase x = ePhase (x / 2) * ePhase (x / 2) := by
    rw [← ePhase_add]; congr 1; ring
  have h₂ : 1 = ePhase (x / 2) * ePhase (-(x / 2)) := by
    rw [← ePhase_add, add_neg_cancel, ePhase_zero]
  have h₃ : ePhase (x / 2) + ePhase (-(x / 2)) =
      2 * (Real.cos (Real.pi * x) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, (phase_parts _).1,
      (phase_parts _).2, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    · rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring,
        show 2 * Real.pi * -(x / 2) = -(Real.pi * x) by ring, Real.cos_neg]
      norm_num
      ring
    · rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring,
        show 2 * Real.pi * -(x / 2) = -(Real.pi * x) by ring, Real.sin_neg]
      norm_num
  have h₄ : ePhase (x / 2) - ePhase (-(x / 2)) =
      2 * Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, (phase_parts _).1,
      (phase_parts _).2, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    · rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring,
        show 2 * Real.pi * -(x / 2) = -(Real.pi * x) by ring, Real.cos_neg]
      norm_num
    · rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring,
        show 2 * Real.pi * -(x / 2) = -(Real.pi * x) by ring, Real.sin_neg]
      norm_num
      ring
  constructor
  · rw [← h₃, mul_add, ← h₁, ← h₂]
  · rw [← h₄, mul_sub, ← h₁, ← h₂]

private theorem phase_sub_one_ne {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) :
    ePhase x - 1 ≠ 0 := by
  rw [(phase_half x).2]
  apply mul_ne_zero
  · intro hh
    simpa [hh] using norm_ePhase (x / 2)
  · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hx)

private theorem phase_ratio (x : ℝ) (hx : Real.sin (Real.pi * x) ≠ 0) :
    (ePhase x + 1) / (ePhase x - 1) = -Complex.I * (Real.cot (Real.pi * x) : ℂ) := by
  apply (div_eq_iff (phase_sub_one_ne hx)).mpr
  rw [(phase_half x).1, (phase_half x).2, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hx]
  ring_nf
  rw [Complex.I_sq]
  have hz : ((Real.sin (x * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    simpa only [mul_comm x] using Complex.ofReal_ne_zero.mpr hx
  rw [mul_assoc _ (↑(Real.sin (x * Real.pi)) : ℂ), mul_inv_cancel₀ hz, mul_one]
  ring

private def cotPoly (n : ℕ) (x : ℝ) : ℝ :=
  (trapez (fun j => ePhase ((j : ℝ) * x)) n).im

private theorem cotPoly_formula (n : ℕ) {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) :
    cotPoly n x = Real.sin (Real.pi * (n : ℝ) * x) ^ 2 * Real.cot (Real.pi * x) := by
  have hne := phase_sub_one_ne hx
  have he := trapez_powers (ePhase x) n
  have hT : trapez (fun j => ePhase x ^ j) n =
      (ePhase x + 1) / (ePhase x - 1) * (ePhase ((n : ℝ) * x) - 1) / 2 := by
    rw [← phase_nat_pow]
    apply mul_right_cancel₀ hne
    rw [he]
    field_simp [hne]

  simp only [phase_nat_pow] at hT
  rw [cotPoly, hT, phase_ratio x hx, div_eq_mul_inv]
  rw [show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re,
    (phase_parts _).1]
  rw [show 2 * Real.pi * ((n : ℝ) * x) = 2 * (Real.pi * (n : ℝ) * x) by ring,
    Real.cos_two_mul_eq_one_sub]
  ring

private def arcV (n K : ℕ) (x : ℝ) : ℝ :=
  trapez (fun j => fejerK n (x + (j : ℝ) / n)) K / n -
    (cotPoly n x - cotPoly n (x + (K : ℝ) / n)) / (Real.pi * n)

private def arcQ (n K : ℕ) (x : ℝ) : ℝ :=
  (fejerK n x + fejerK n (x + (K : ℝ) / n)) / (2 * n)

private theorem arc_outside {n m : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x)
    (hx' : x + ((m : ℝ) + 1) / n < 1) :
    0 ≤ arcV n (m+1) x ∧ arcV n (m+1) x ≤ arcQ n (m+1) x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let h := Real.pi / (n : ℝ)
  let a := Real.pi * x
  let f (j : ℕ) := (Real.sin (a + (j : ℝ) * h))⁻¹ ^ 2
  let S := Real.sin (Real.pi * (n : ℝ) * x) ^ 2
  have hwidth (j : ℕ) : Real.pi * (x + (j : ℝ) / n) = a + (j : ℝ) * h := by
    dsimp [a, h]
    ring
  have hsint (j : ℕ) : Real.pi * (n : ℝ) * (x + (j : ℝ) / n) =
      Real.pi * (n : ℝ) * x + (j : ℝ) * Real.pi := by
    field_simp [hnR.ne']
  have hSin (j : ℕ) : Real.sin (Real.pi * (n : ℝ) * (x + (j : ℝ) / n)) ^ 2 = S := by
    rw [hsint, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num [S]
  have hab : a + ((m : ℝ) + 1) * h < Real.pi := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← hwidth]
    rw [Nat.cast_add, Nat.cast_one]
    simpa using mul_lt_mul_of_pos_left hx' Real.pi_pos
  have hf (j : ℕ) (hj : j ≤ m+1) :
      fejerK n (x + (j : ℝ) / n) = (S / n) * f j := by
    have hh : Real.pi * (x + (j : ℝ) / n) ∈ Set.Ioo 0 Real.pi := by
      rw [hwidth]
      refine ⟨by dsimp [a,h]; positivity, ?_⟩
      apply lt_of_le_of_lt _ hab
      gcongr
      exact_mod_cast (show j ≤ m+1 from hj)
    rw [fejerK_eq_sin_sq hn (Real.sin_pos_of_mem_Ioo hh).ne', div_pow, hSin, hwidth]
    simp only [f, inv_pow]
    ring
  have hc0 : Real.sin (Real.pi * x) ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx) _).ne'
    dsimp [a, h] at hab
    exact (le_add_of_nonneg_right (by positivity)).trans_lt hab
  have hc1 : Real.sin (Real.pi * (x + ((m+1 : ℕ) : ℝ) / n)) ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
    rw [hwidth, Nat.cast_add, Nat.cast_one]
    exact hab
  have hC := cot_grid (a := a) (h := h) (by dsimp [a]; positivity)
    (by dsimp [h]; positivity) m hab
  have hT : trapez (fun j => fejerK n (x + (j : ℝ) / n)) (m+1) =
      (S/n) * ((∑ j ∈ range m, f (j+1)) + (f 0 + f (m+1))/2) := by
    rw [trapez_succ, hf 0 (by omega), hf (m+1) (by omega)]
    have hs : (∑ j ∈ range m, fejerK n (x + ((j+1 : ℕ) : ℝ) / n)) =
        (S/n) * ∑ j ∈ range m, f (j+1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => hf (j+1) (Nat.succ_le_succ (Nat.le_of_lt (mem_range.mp hj)))
    rw [hs]
    ring
  unfold arcV arcQ
  rw [hT, cotPoly_formula n hc0, cotPoly_formula n hc1, hSin, hwidth, Nat.cast_add, Nat.cast_one]
  have hq0 : fejerK n x = (S/n)*f 0 := by simpa using hf 0 (by omega)
  have hq1 := hf (m+1) (Nat.le_refl _)
  rw [Nat.cast_add, Nat.cast_one] at hq1
  rw [hq0, hq1]
  let L := ∑ j ∈ range m, f (j+1)
  let B := (f 0 + f (m+1)) / 2
  let D := Real.cot a - Real.cot (a + ((m : ℝ) + 1) * h)
  have hD : h * L ≤ D ∧ D ≤ h * (L + B) := by
    simpa only [L, B, D, f, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] using hC
  have hscale (t : ℝ) : S/n*t/n = (S/(Real.pi*n))*(h*t) := by
    dsimp only [h]
    field_simp [hnR.ne', Real.pi_ne_zero]
  have hs : 0 ≤ S/(Real.pi * (n : ℝ)) := by dsimp only [S]; positivity
  have hf' : (S/n*f 0 + S/n*f (m+1))/(2*n) = S/n*B/n := by
    dsimp only [B]
    ring
  rw [hf', ← show S = Real.sin (Real.pi * (n : ℝ) * x) ^ 2 from rfl, ← mul_sub]
  change 0 ≤ S/n*(L+B)/n - S*D/(Real.pi*n) ∧
    S/n*(L+B)/n - S*D/(Real.pi*n) ≤ S/n*B/n
  rw [hscale, hscale, show S*D/(Real.pi*n) = S/(Real.pi*n)*D by ring]
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hD.2 hs)
  · have hh := mul_le_mul_of_nonneg_left hD.1 hs
    linear_combination hh

private theorem trapez_append {R : Type*} [Field R] (f : ℕ → R) (n m : ℕ) :
    trapez f (n+m) = trapez f n + trapez (fun j => f (n+j)) m := by
  unfold trapez
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

private theorem cotPoly_periodic (n : ℕ) (x : ℝ) (b : ℤ) :
    cotPoly n (x + (b : ℝ)) = cotPoly n x := by
  unfold cotPoly trapez
  have h (j : ℕ) : ePhase ((j : ℝ) * (x + (b : ℝ))) = ePhase ((j : ℝ) * x) := by
    rw [mul_add, ← show (((j : ℤ) * b : ℤ) : ℝ) = (j : ℝ) * (b : ℝ) by push_cast; rfl,
      ePhase_add_int]
  simp only [h]

private theorem arcV_add_int (n K : ℕ) (x : ℝ) (b : ℤ) :
    arcV n K (x + b) = arcV n K x := by
  unfold arcV
  have hh (j : ℕ) : x + (b : ℝ) + (j : ℝ) / n = x + (j : ℝ) / n + (b : ℝ) := by ring
  simp only [hh, fejerK_add_int, cotPoly_periodic]

private theorem arcQ_add_int (n K : ℕ) (x : ℝ) (b : ℤ) :
    arcQ n K (x + b) = arcQ n K x := by
  unfold arcQ
  rw [fejerK_add_int, show x + (b : ℝ) + (K : ℝ) / n =
    x + (K : ℝ) / n + (b : ℝ) by ring, fejerK_add_int]

private theorem phase_grid_sum {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (hk : k.natAbs < n) :
    ∑ j ∈ range n, ePhase ((k : ℝ) * ((j : ℝ) / n)) =
      if k = 0 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ePhase_zero]
  · have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hkR : (k : ℝ) / n ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr h) hnR.ne'
    have hk1 : |(k : ℝ) / n| < 1 := by
      rw [abs_div, abs_of_pos hnR, div_lt_one hnR, ← Int.cast_abs]
      exact_mod_cast (show |k| < (n : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast hk)
    have hs : Real.sin (Real.pi * ((k : ℝ) / n)) ≠ 0 := by
      intro he
      obtain ⟨i, hi⟩ := (Real.sin_eq_zero_iff.mp he)
      have heq : (k : ℝ) / n = (i : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        simpa [mul_comm] using hi.symm
      rw [heq, ← Int.cast_abs] at hk1
      have hi' : |i| < (1 : ℤ) := by exact_mod_cast hk1
      have hiz : i = 0 := by rw [abs_lt] at hi'; omega
      exact hkR (by simp [heq, hiz])
    have he (j : ℕ) :
        ePhase ((k : ℝ) * ((j : ℝ) / n)) = ePhase ((k : ℝ) / n) ^ j := by
      rw [phase_nat_pow]
      congr 1
      ring
    simp only [he]
    apply (mul_right_cancel₀ (phase_sub_one_ne hs))
    rw [geom_sum_mul, zero_mul, phase_nat_pow, mul_comm (n : ℝ), div_mul_cancel₀ _ hnR.ne',
      ePhase_int, sub_self]

private theorem sum_fejer_grid {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (∑ j ∈ range n, fejerK n (x + (j : ℝ) / n)) = n := by
  have he (j : ℕ) (k : ℤ) :
      ePhase ((k : ℝ) * (x + (j : ℝ) / n)) =
        ePhase ((k : ℝ) * x) * ePhase ((k : ℝ) * ((j : ℝ) / n)) := by
    rw [mul_add, ePhase_add]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, fejerK_eq_fourier hn, he, ← mul_assoc, Complex.ofReal_natCast]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hS (k : ℤ) (hk : k ∈ Icc (-(n : ℤ)+1) ((n : ℤ)-1)) :
      (((1 - |(k : ℝ)| / (n : ℝ) : ℝ) : ℂ) * ePhase ((k : ℝ) * x)) *
        (∑ j ∈ range n, ePhase ((k : ℝ) * ((j : ℝ) / n))) =
        if k = 0 then (n : ℂ) else 0 := by
    have hk' := Finset.mem_Icc.mp hk
    rw [phase_grid_sum hn k (by omega)]
    split_ifs with h
    · simp [h, ePhase_zero]
    · simp
  rw [Finset.sum_congr rfl hS, Finset.sum_ite_eq', ite_eq_left]
  apply Finset.mem_Icc.mpr
  omega

private theorem arc_complement {n K : ℕ} (hn : 1 ≤ n) (hK : K ≤ n) (x : ℝ) :
    arcV n K x + arcV n (n-K) (x + (K : ℝ) / n) = 1 ∧
    arcQ n (n-K) (x + (K : ℝ) / n) = arcQ n K x := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : x + (K : ℝ) / n + ((n-K : ℕ) : ℝ) / n = x + (1 : ℤ) := by
    rw [Nat.cast_sub hK]
    push_cast
    field_simp
    ring
  have hf : fejerK n (x + (1 : ℤ)) = fejerK n x := fejerK_add_int n x 1
  have hc : cotPoly n (x + (1 : ℤ)) = cotPoly n x := cotPoly_periodic n x 1
  have hT : trapez (fun j => fejerK n (x + (j : ℝ) / n)) K +
      trapez (fun j => fejerK n (x + (K : ℝ) / n + (j : ℝ) / n)) (n-K) = n := by
    have hh (j : ℕ) : x + (K : ℝ) / n + (j : ℝ) / n =
        x + ((K+j : ℕ) : ℝ) / n := by push_cast; ring
    simp only [hh, ← trapez_append, Nat.add_sub_of_le hK]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [trapez_succ]
    have hE : fejerK (m+1) (x + ((m+1 : ℕ) : ℝ) / ((m+1 : ℕ) : ℝ)) =
        fejerK (m+1) (x + (0 : ℕ) / ((m+1 : ℕ) : ℝ)) := by
      push_cast
      rw [div_self (by positivity : (m : ℝ) + 1 ≠ 0)]
      simpa using fejerK_add_int (m+1) x 1
    rw [hE]
    have hsum := sum_fejer_grid (n := m+1) (by omega) x
    rw [Finset.sum_range_succ'] at hsum
    linarith only [hsum]
  constructor
  · unfold arcV
    rw [he, hc]
    calc
      _ = (trapez (fun j => fejerK n (x + (j : ℝ) / n)) K +
          trapez (fun j => fejerK n (x + (K : ℝ) / n + (j : ℝ) / n)) (n-K)) / n := by ring
      _ = _ := by rw [hT, div_self hnR]
  · unfold arcQ
    rw [he, hf, add_comm (fejerK n (x + (K : ℝ) / n))]

private theorem continuous_cotPoly (n : ℕ) : Continuous (cotPoly n) := by
  unfold cotPoly trapez
  apply Complex.continuous_im.comp
  apply continuous_finsetSum
  intro j _
  exact ((continuous_ePhase.comp (continuous_const.mul continuous_id)).add
    (continuous_ePhase.comp (continuous_const.mul continuous_id))).div_const _

private theorem continuous_arcV (n K : ℕ) : Continuous (arcV n K) := by
  unfold arcV trapez
  apply Continuous.sub
  · apply Continuous.div_const
    change Continuous (fun x : ℝ => ∑ j ∈ range K,
      (fejerK n (x + (j : ℝ)/n) + fejerK n (x + ((j+1 : ℕ) : ℝ)/n))/2)
    apply continuous_finsetSum
    intro j _
    exact (((fejerK_continuous n).comp (continuous_id.add continuous_const)).add
      ((fejerK_continuous n).comp (continuous_id.add continuous_const))).div_const _
  · exact ((continuous_cotPoly n).sub
      ((continuous_cotPoly n).comp (continuous_id.add continuous_const))).div_const _

private theorem continuous_arcQ (n K : ℕ) : Continuous (arcQ n K) := by
  exact ((fejerK_continuous n).add
    ((fejerK_continuous n).comp (continuous_id.add continuous_const))).div_const _

private theorem arc_outside_closed {n K : ℕ} (hK : 1 ≤ K) (hn : K < n) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1 - (K : ℝ) / n) :
    0 ≤ arcV n K x ∧ arcV n K x ≤ arcQ n K x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hK' : (K : ℝ) / n < 1 := (div_lt_one hnR).mpr (by exact_mod_cast hn)
  let S : Set ℝ := {x | 0 ≤ arcV n K x ∧ arcV n K x ≤ arcQ n K x}
  have hS : IsClosed S := (isClosed_le continuous_const (continuous_arcV n K)).inter
    (isClosed_le (continuous_arcV n K) (continuous_arcQ n K))
  suffices he : Set.Icc 0 (1 - (K : ℝ) / n) ⊆ S from he ⟨hx, hx'⟩
  rw [← closure_Ioo (sub_pos.mpr hK').ne]
  apply closure_minimal _ hS
  intro y hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  apply arc_outside (by omega) hy.1
  have h := hy.2
  rw [Nat.cast_succ] at h
  linarith only [h]

private theorem arc_certificate_point (x : ℝ) :
    let V := arcV 190 19 (x - 1/20)
    let Q := arcQ 190 19 (x - 1/20)
    0 ≤ V ∧ V ≤ 1 ∧
    |(if Int.fract x ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ Int.fract x
      then (1 : ℝ) else 0) - V| ≤ Q := by
  classical
  have hfract := Int.fract_add_floor x
  have he : x - 1 / 20 = Int.fract x - 1 / 20 + (⌊x⌋ : ℤ) := by linarith
  dsimp only
  rw [he, arcV_add_int, arcQ_add_int]
  let t := Int.fract x
  have ht : 0 ≤ t := Int.fract_nonneg x
  have ht' : t < 1 := Int.fract_lt_one x
  change 0 ≤ arcV 190 19 (t - 1/20) ∧ arcV 190 19 (t - 1/20) ≤ 1 ∧
    |(if t ≤ (1 : ℝ)/20 ∨ (19 : ℝ)/20 ≤ t then (1 : ℝ) else 0) -
      arcV 190 19 (t - 1/20)| ≤ arcQ 190 19 (t - 1/20)
  have hq (y : ℝ) : arcQ 190 19 y ≤ 1 := by
    have hb (u : ℝ) : fejerK 190 u ≤ 190 := by
      have H := sum_fejer_grid (n := 190) (by decide) u
      have H' := Finset.single_le_sum (s := range 190)
        (f := fun j : ℕ => fejerK 190 (u + (j : ℝ)/190)) (fun j _ => fejerK_nonneg _ _)
        (show 0 ∈ range 190 by decide)
      norm_num only [Nat.cast_ofNat] at H
      rw [H] at H'
      simpa using H'
    change (fejerK 190 y + fejerK 190 (y+19/190))/(2*190) ≤ 1
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [hb y, hb (y + 19 / 190)])
  have hsmall (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 9/10) :
      0 ≤ arcV 190 19 y ∧ arcV 190 19 y ≤ arcQ 190 19 y := by
    apply arc_outside_closed (by decide) (by decide) hy
    norm_num
    linarith only [hy']
  have hlarge (y : ℝ) (hy : 9/10 ≤ y) (hy' : y ≤ 1) :
      0 ≤ arcV 190 19 y ∧ arcV 190 19 y ≤ 1 ∧
      1 - arcV 190 19 y ≤ arcQ 190 19 y := by
    have hy0 : 0 ≤ y + 19 / 190 - 1 := by linarith
    have hy1 : y + 19 / 190 - 1 ≤ 1 - (171 : ℝ) / 190 := by linarith
    have hb := arc_outside_closed (n := 190) (K := 171) (by decide) (by decide) hy0 hy1
    have hEq : y + (19 : ℝ) / 190 = y + 19 / 190 - 1 + (1 : ℤ) := by norm_num
    have hc := arc_complement (n := 190) (K := 19) (by decide) (by decide) y
    change arcV 190 19 y + arcV 190 171 (y + 19 / 190) = 1 ∧
      arcQ 190 171 (y + 19 / 190) = arcQ 190 19 y at hc
    rw [hEq, arcV_add_int, arcQ_add_int] at hc
    have hq' := hq y
    exact ⟨by linarith only [hb.2, hc.1, hc.2, hq'],
      by linarith only [hb.1, hc.1], by linarith only [hb.2, hc.1, hc.2]⟩
  by_cases h₁ : t ≤ 1/20
  · have hV : arcV 190 19 (t - 1/20) = arcV 190 19 (t - 1/20 + 1) := by
      simpa using (arcV_add_int 190 19 (t - 1/20) 1).symm
    have hQ : arcQ 190 19 (t - 1/20) = arcQ 190 19 (t - 1/20 + 1) := by
      simpa using (arcQ_add_int 190 19 (t - 1/20) 1).symm
    rcases hlarge (t - 1/20 + 1) (by linarith) (by linarith) with ⟨h0,h1,h2⟩
    rw [hV,hQ,ite_eq_left (Or.inl h₁), abs_of_nonneg (sub_nonneg.mpr h1)]
    exact ⟨h0,h1,h2⟩
  · by_cases h₂ : 19/20 ≤ t
    · rcases hlarge (t - 1/20) (by linarith) (by linarith) with ⟨h0,h1,h2⟩
      rw [ite_eq_left (Or.inr h₂), abs_of_nonneg (sub_nonneg.mpr h1)]
      exact ⟨h0,h1,h2⟩
    · rcases hsmall (t - 1/20) (by linarith) (by linarith) with ⟨h0,h1⟩
      rw [ite_eq_right (not_or.mpr ⟨h₁,h₂⟩), zero_sub, abs_neg, abs_of_nonneg h0]
      exact ⟨h0,h1.trans (hq _),h1⟩

/-! ## Fourier expansion and bounds on the coefficients -/

private abbrev band : Finset ℤ := Icc (-189) 189

private theorem sum_band {R : Type*} [AddCommMonoid R] (f : ℤ → R) :
    (∑ k ∈ band, f k) = f 0 +
      ∑ j ∈ range 189, (f ((j : ℤ)+1) + f (-((j : ℤ)+1))) := by
  have hpos : (∑ k ∈ Icc (1 : ℤ) 189, f k) = ∑ j ∈ range 189, f ((j : ℤ) + 1) := by
    apply Finset.sum_bij (fun k _ => (k-1).toNat)
    · intro k hk
      have hh := mem_Icc.mp hk
      simp only [mem_range]
      omega
    · intro k hk l hl he
      have h1 := mem_Icc.mp hk
      have h2 := mem_Icc.mp hl
      omega
    · intro j hj
      have h := mem_range.mp hj
      exact ⟨(j : ℤ)+1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hh := mem_Icc.mp hk
      rw [Int.toNat_of_nonneg (by omega)]
      congr 1
      omega
  have hneg : (∑ k ∈ Icc (-189 : ℤ) (-1), f k) = ∑ j ∈ range 189, f (-((j : ℤ) + 1)) := by
    apply Finset.sum_bij (fun k _ => (-k-1).toNat)
    · intro k hk
      have hh := mem_Icc.mp hk
      simp only [mem_range]
      omega
    · intro k hk l hl he
      have h1 := mem_Icc.mp hk
      have h2 := mem_Icc.mp hl
      omega
    · intro j hj
      have h := mem_range.mp hj
      exact ⟨-((j : ℤ)+1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hh := mem_Icc.mp hk
      rw [Int.toNat_of_nonneg (by omega)]
      congr 1
      omega
  have hdis : Disjoint (Icc (1 : ℤ) 189) (Icc (-189) (-1)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have ha := Finset.mem_Icc.mp hk
    have hb := Finset.mem_Icc.mp hk'
    omega
  have h0 : (0 : ℤ) ∉ Icc 1 189 ∪ Icc (-189) (-1) := by simp
  have hU : band = insert 0 (Icc 1 189 ∪ Icc (-189) (-1)) := by
    ext k
    simp only [band, mem_Icc, mem_insert, mem_union]
    omega
  rw [hU, sum_insert h0, sum_union hdis, hpos, hneg, sum_add_distrib]

private theorem trapez_linear (c : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    trapez (fun j => c * f j) n = c * trapez f n := by
  unfold trapez
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem trapez_sum {α : Type*} (s : Finset α) (f : α → ℕ → ℂ) (n : ℕ) :
    trapez (fun j => ∑ k ∈ s, f k j) n = ∑ k ∈ s, trapez (f k) n := by
  unfold trapez
  simp only [← Finset.sum_add_distrib, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem phase_symmetric_sub (x : ℝ) :
    ePhase (x/2) - ePhase (-(x/2)) = 2 * Complex.I * (Real.sin (Real.pi*x) : ℂ) := by
  have h := (phase_half x).2
  rw [show ePhase x = ePhase (x/2) * ePhase (x/2) by
    rw [← ePhase_add]; congr 1; ring] at h
  have h1 : ePhase (x/2) * ePhase (-(x/2)) = 1 := by
    rw [← ePhase_add, add_neg_cancel, ePhase_zero]
  have hn : ePhase (x/2) ≠ 0 := by
    intro he
    simpa [he] using norm_ePhase (x/2)
  apply mul_left_cancel₀ hn
  rw [mul_sub, h1, h]

private def arcWeight (k : ℤ) : ℝ := (1 - |(k : ℝ)| / 190) / 190

private def arcSin (k : ℤ) : ℝ := Real.sin (Real.pi * (k.natAbs : ℝ) / 10)

private def arcCore (k : ℤ) : ℝ :=
  if k = 0 then 19 else Real.sin (Real.pi * (k : ℝ) / 10) * Real.cot (Real.pi * (k : ℝ) / 190)

private def arcVCoeff (k : ℤ) : ℝ := arcWeight k * arcCore k + arcSin k / (Real.pi * 190)

private def arcQCoeff (k : ℤ) : ℝ := arcWeight k * Real.cos (Real.pi * (k : ℝ) / 10)

private theorem phase_arcCore (k : ℤ) (hk : k ∈ band) :
    trapez (fun j => ePhase ((k : ℝ) * ((j : ℝ)/190 - 1/20))) 19 =
      (arcCore k : ℂ) := by
  by_cases h0 : k = 0
  · subst k
    norm_num [trapez, arcCore, ePhase_zero]
  let b := (k : ℝ) / 190
  have hsin : Real.sin (Real.pi * b) ≠ 0 := by
    have hh := Finset.mem_Icc.mp hk
    have hL : (-190 : ℝ) < (k : ℝ) := by exact_mod_cast (show (-190 : ℤ) < k by omega)
    have hU : (k : ℝ) < 190 := by exact_mod_cast (show k < (190 : ℤ) by omega)
    rcases lt_or_gt_of_ne h0 with h | h
    · have hR : (k : ℝ) < 0 := by exact_mod_cast h
      have hp : 0 < -(Real.pi * b) := by dsimp [b]; linarith only [mul_neg_of_pos_of_neg Real.pi_pos hR]
      have hq : -(Real.pi * b) < Real.pi := by
        dsimp [b]
        nlinarith only [mul_lt_mul_of_pos_left hL Real.pi_pos]
      simpa only [Real.sin_neg, neg_ne_zero] using (Real.sin_pos_of_pos_of_lt_pi hp hq).ne'
    · have hR : 0 < (k : ℝ) := by exact_mod_cast h
      apply (Real.sin_pos_of_pos_of_lt_pi (by dsimp [b]; positivity) _).ne'
      dsimp [b]
      nlinarith only [mul_lt_mul_of_pos_left hU Real.pi_pos]
  have h (j : ℕ) : ePhase ((k : ℝ) * ((j : ℝ)/190 - 1/20)) =
      ePhase (-((k : ℝ)/20)) * ePhase b ^ j := by
    rw [phase_nat_pow, ← ePhase_add]
    congr 1
    dsimp [b]
    ring
  have hT : trapez (fun j => ePhase b ^ j) 19 =
      (ePhase b + 1) / (ePhase b - 1) * (ePhase ((k : ℝ)/10) - 1) / 2 := by
    apply mul_right_cancel₀ (phase_sub_one_ne hsin)
    rw [trapez_powers, phase_nat_pow, show ((19 : ℕ) : ℝ) * b = (k : ℝ)/10 by
      dsimp [b]; ring]
    field_simp [phase_sub_one_ne hsin]
  simp only [h, trapez_linear, hT, phase_ratio b hsin, arcCore, ite_eq_right h0]
  have hdiff : ePhase (-((k : ℝ)/20)) * (ePhase ((k : ℝ)/10) - 1) =
      2 * Complex.I * (Real.sin (Real.pi * (k : ℝ) / 10) : ℂ) := by
    rw [mul_sub, mul_one, ← ePhase_add,
      show -((k : ℝ)/20) + (k : ℝ)/10 = ((k : ℝ)/10)/2 by ring,
      show -((k : ℝ)/20) = -(((k : ℝ)/10)/2) by ring, phase_symmetric_sub]
    rw [show Real.pi * ((k : ℝ)/10) = Real.pi*(k : ℝ)/10 by ring]
  rw [show ePhase (-((k : ℝ)/20)) *
      (-Complex.I * (Real.cot (Real.pi*b) : ℂ) * (ePhase ((k : ℝ)/10) - 1) / 2) =
    (-Complex.I * (Real.cot (Real.pi*b) : ℂ)) *
      (ePhase (-((k : ℝ)/20)) * (ePhase ((k : ℝ)/10) - 1)) / 2 by ring, hdiff]
  rw [Complex.ofReal_mul, show Real.pi * b = Real.pi * (k : ℝ) / 190 by dsimp [b]; ring]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem fejer_shift_expansion (x t : ℝ) :
    (fejerK 190 (x+t) : ℂ) = ∑ k ∈ band,
      ((1 - |(k : ℝ)|/190 : ℝ) : ℂ) * ePhase ((k : ℝ)*t) * ePhase ((k : ℝ)*x) := by
  rw [fejerK_eq_fourier (m := 190) (by decide)]
  have hs : Icc (-((190 : ℕ) : ℤ)+1) (((190 : ℕ) : ℤ)-1) = band := by
    rw [show -((190 : ℕ) : ℤ)+1 = -189 by norm_num, show ((190 : ℕ) : ℤ)-1 = 189 by norm_num]
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_add, ePhase_add]
  push_cast
  ac_rfl

private theorem cast_trapez (f : ℕ → ℝ) (n : ℕ) :
    ((trapez f n : ℝ) : ℂ) = trapez (fun j => (f j : ℂ)) n := by
  simp only [trapez, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]

private theorem arcTrap_expansion (x : ℝ) :
    ((trapez (fun j => fejerK 190 (x - 1/20 + (j : ℝ)/190)) 19 / 190 : ℝ) : ℂ) =
      ∑ k ∈ band, ((arcWeight k * arcCore k : ℝ) : ℂ) * ePhase ((k : ℝ)*x) := by
  rw [Complex.ofReal_div, cast_trapez, Complex.ofReal_ofNat]
  simp_rw [show ∀ j : ℕ, x - 1/20 + (j : ℝ)/190 = x + ((j : ℝ)/190 - 1/20) by intro; ring,
    fejer_shift_expansion, trapez_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  let w : ℂ := ((1 - |(k : ℝ)| / 190 : ℝ) : ℂ)
  change trapez (fun j => w * ePhase ((k : ℝ)*((j : ℝ)/190 - 1/20)) *
    ePhase ((k : ℝ)*x)) 19 / 190 = _
  have he (j : ℕ) : w * ePhase ((k : ℝ)*((j : ℝ)/190 - 1/20)) * ePhase ((k : ℝ)*x) =
    (w * ePhase ((k : ℝ)*x)) * ePhase ((k : ℝ)*((j : ℝ)/190 - 1/20)) := by ring
  simp_rw [he]
  rw [trapez_linear, phase_arcCore k hk, arcWeight, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  dsimp only [w]
  ring

private theorem arcPhasePair (x : ℝ) :
    ePhase x + ePhase (-x) = (2 : ℂ) * ((ePhase x).re : ℂ) := by
  rw [← star_ePhase]
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem arcCot_term (k x : ℝ) :
    ((ePhase (k*(x - 1/20))).im - (ePhase (k*(x+1/20))).im : ℝ) =
      -2 * Real.sin (Real.pi*k/10) * (ePhase (k*x)).re := by
  have he : ePhase (k*(x - 1/20)) - ePhase (k*(x+1/20)) =
      -(2 * Complex.I * (Real.sin (Real.pi*k/10) : ℂ)) * ePhase (k*x) := by
    rw [mul_sub, mul_add, sub_eq_add_neg (k*x), ePhase_add, ePhase_add, ← mul_sub,
      show k * (1 / 20) = (k / 10) / 2 by ring, ← neg_sub, phase_symmetric_sub]
    rw [show Real.pi * (k/10) = Real.pi*k/10 by ring]
    ring
  have h := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
  norm_num at h
  linarith only [h]

private theorem arcCot_expansion (x : ℝ) :
    ((cotPoly 190 (x-1/20) - cotPoly 190 (x+1/20) : ℝ) : ℂ) =
      -(∑ k ∈ band, (arcSin k : ℂ) * ePhase ((k : ℝ)*x)) := by
  unfold cotPoly
  rw [show 190 = 189 + 1 by decide, trapez_succ, trapez_succ, Complex.ofReal_sub]
  have htop : ePhase (↑(189+1 : ℕ) * (x - 1/20)) =
      ePhase (↑(189+1 : ℕ) * (x + 1/20)) := by
    have he : ((189+1 : ℕ) : ℝ) * (x+1/20) =
        ((189+1 : ℕ) : ℝ) * (x-1/20) + (19 : ℤ) := by norm_num; ring
    rw [he, ePhase_add_int]
  rw [htop]
  simp only [Nat.cast_zero, zero_mul, ePhase_zero]
  rw [← Complex.ofReal_sub]
  have hsub : ((∑ j ∈ range 189, ePhase (↑(j+1 : ℕ) * (x - 1/20))) +
        (1 + ePhase (↑(189+1 : ℕ) * (x + 1/20)))/2).im -
      ((∑ j ∈ range 189, ePhase (↑(j+1 : ℕ) * (x + 1/20))) +
        (1 + ePhase (↑(189+1 : ℕ) * (x + 1/20)))/2).im =
      ∑ j ∈ range 189, ((ePhase (↑(j+1 : ℕ) * (x-1/20))).im -
        (ePhase (↑(j+1 : ℕ) * (x+1/20))).im) := by
    simp only [Complex.add_im, Complex.im_sum, Finset.sum_sub_distrib]
    abel
  rw [hsub, Complex.ofReal_sum, sum_band]
  have hzero : arcSin 0 = 0 := by norm_num [arcSin]
  rw [hzero, Complex.ofReal_zero, zero_mul, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [arcCot_term]
  have habs : (((j : ℤ)+1).natAbs : ℝ) = (j : ℝ)+1 := by
    rw [show (j : ℤ) + 1 = ((j+1 : ℕ) : ℤ) by rw [Int.natCast_add, Int.natCast_one], Int.natAbs_natCast, Nat.cast_add, Nat.cast_one]
  simp only [arcSin, Int.natAbs_neg, habs, Int.cast_neg, Int.cast_add, Int.cast_natCast,
    Int.cast_one, Nat.cast_add, Nat.cast_one, neg_mul, ← mul_add, arcPhasePair, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

private theorem arcV_expansion (x : ℝ) :
    (arcV 190 19 (x - 1/20) : ℂ) = ∑ k ∈ band, (arcVCoeff k : ℂ) * ePhase ((k : ℝ)*x) := by
  unfold arcV
  norm_num only [Nat.cast_ofNat]
  rw [Complex.ofReal_sub, arcTrap_expansion, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [show x - 1/20 + (1 : ℝ)/10 = x + 1/20 by ring, arcCot_expansion]
  rw [neg_div, sub_neg_eq_add, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [arcVCoeff, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private theorem arcQ_expansion (x : ℝ) :
    (arcQ 190 19 (x - 1/20) : ℂ) = ∑ k ∈ band, (arcQCoeff k : ℂ) * ePhase ((k : ℝ)*x) := by
  unfold arcQ
  norm_num only [Nat.cast_ofNat]
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  rw [show x - 1/20 = x + -(1/20) by ring,
    show x + -(1/20) + (1 : ℝ)/10 = x + 1/20 by ring, fejer_shift_expansion, fejer_shift_expansion,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : ePhase ((k : ℝ) * -(1 / 20)) + ePhase ((k : ℝ) * (1 / 20)) =
      2 * (Real.cos (Real.pi * (k : ℝ) / 10) : ℂ) := by
    rw [add_comm,
      show (k : ℝ) * -(1/20) = -((k : ℝ) * (1/20)) by ring, arcPhasePair, (phase_parts _).1,
      show 2 * Real.pi * ((k : ℝ) * (1/20)) = Real.pi * (k : ℝ)/10 by ring]
  let w : ℂ := ((1 - |(k : ℝ)| / 190 : ℝ) : ℂ)
  let E := ePhase ((k : ℝ)*x)
  change (w * ePhase ((k : ℝ)* -(1/20)) * E + w * ePhase ((k : ℝ)*(1/20)) * E) /
    (380 : ℂ) = _
  rw [show w * ePhase ((k : ℝ)* -(1/20)) * E + w * ePhase ((k : ℝ)*(1/20)) * E =
    w * (ePhase ((k : ℝ)* -(1/20)) + ePhase ((k : ℝ)*(1/20))) * E by ring, he]
  simp only [arcQCoeff, arcWeight, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  dsimp only [w, E]
  ring

private theorem cot_le_inv {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi) :
    Real.cot x ≤ 1/x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx hx'
  rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hs hx, one_mul]
  by_cases hx₂ : x < Real.pi / 2
  · have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx₂⟩
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (by simpa only [Real.tan_eq_sin_div_cos] using Real.le_tan hx.le hx₂)
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hx₂) (by linarith [Real.pi_pos]))
      hx.le).trans hs.le

private theorem cot_lower {x : ℝ} (hx : 0 < x) (hx' : x < Real.pi) :
    -(1/(Real.pi-x)) ≤ Real.cot x := by
  have h := cot_le_inv (sub_pos.mpr hx') (show Real.pi - x < Real.pi by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div] at h
  rw [Real.cot_eq_cos_div_sin]
  linarith only [h]

private theorem arcVCoeff_zero : arcVCoeff 0 = 1 / 10 := by
  norm_num [arcVCoeff, arcWeight, arcCore, arcSin]

private theorem arcQCoeff_zero : arcQCoeff 0 = 1 / 190 := by
  norm_num [arcQCoeff, arcWeight]

private theorem arcVCoeff_neg (k : ℤ) : arcVCoeff (-k) = arcVCoeff k := by
  by_cases hk : k = 0
  · simp [hk]
  have hneg : Real.pi * (↑(-k) : ℝ) / 190 = -(Real.pi * (k : ℝ) / 190) := by push_cast; ring
  have hneg' : Real.pi * (↑(-k) : ℝ) / 10 = -(Real.pi * (k : ℝ) / 10) := by push_cast; ring
  simp only [arcVCoeff, arcWeight, arcSin, arcCore, Int.cast_neg, abs_neg, neg_eq_zero,
    ite_eq_right hk, Int.natAbs_neg]
  rw [← Int.cast_neg, hneg, hneg', Real.sin_neg, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg, neg_mul_neg]

private theorem arcVCoeff_pos_bound (m : ℕ) (hm : 0 < m) (hm' : m < 190) :
    |arcVCoeff (m : ℤ)| ≤ |Real.sin (Real.pi * (m : ℝ) / 10)| / (Real.pi * (m : ℝ)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmR' : (m : ℝ) < 190 := by exact_mod_cast hm'
  let x := Real.pi * (m : ℝ) / 190
  let s := Real.sin (Real.pi * (m : ℝ) / 10)
  let t := 1 - (m : ℝ) / 190
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x < Real.pi := by
    dsimp [x]
    linarith only [mul_lt_mul_of_pos_left hmR' Real.pi_pos]
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hw : 0 ≤ t * Real.cot x + 1 / Real.pi := by
    have hb := mul_le_mul_of_nonneg_left (cot_lower hx hx') ht
    have hEq : t * -(1/(Real.pi-x)) = -(1/Real.pi) := by
      have he : Real.pi - x = Real.pi * t := by dsimp [t,x]; ring
      rw [he]
      have ht' : t ≠ 0 := by dsimp [t]; linarith
      field_simp [Real.pi_ne_zero, ht']
    rw [hEq] at hb
    linarith only [hb]
  have hW : t * Real.cot x + 1 / Real.pi ≤ 190 / (Real.pi * (m : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left (cot_le_inv hx hx') ht
    have he : t * (1 / x) + 1 / Real.pi = 190 / (Real.pi * (m : ℝ)) := by
      dsimp only [x,t]
      field_simp [hmR.ne', Real.pi_ne_zero]
      ring
    rw [← he]
    exact add_le_add_left hh _
  have he : arcVCoeff (m : ℤ) = (s / 190) * (t * Real.cot x + 1 / Real.pi) := by
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [arcVCoeff, arcWeight, arcCore, arcSin, Int.cast_natCast, Int.natAbs_natCast,
      abs_of_nonneg hmR.le, ite_eq_right hm0]
    dsimp only [s,t,x]
    ring
  rw [he, abs_mul, abs_of_nonneg hw, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 190)]
  have h := mul_le_mul_of_nonneg_left hW (show 0 ≤ |s|/190 by positivity)
  calc
    _ ≤ |s| / 190 * (190 / (Real.pi * (m : ℝ))) := h
    _ = _ := by
      change _ = |s| / (Real.pi * (m : ℝ))
      field_simp [Real.pi_ne_zero, hmR.ne']

end


noncomputable section

/-! ## The rational bound for the sum of coefficient cubes -/

private def sinBound (n : ℕ) : ℝ :=
  match n % 10 with
  | 0 => 0
  | 1 | 9 => 310 / 1000
  | 2 | 8 => 588 / 1000
  | 3 | 7 => 810 / 1000
  | 4 | 6 => 952 / 1000
  | _ => 1

private theorem sinBound_aux :
    |Real.sin (Real.pi / 10)| ≤ 310 / 1000 ∧
    |Real.sin (2 * Real.pi / 10)| ≤ 588 / 1000 ∧
    |Real.sin (3 * Real.pi / 10)| ≤ 810 / 1000 ∧
    |Real.sin (4 * Real.pi / 10)| ≤ 952 / 1000 := by
  have hp := Real.pi_pos
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg (5 : ℝ)
  have hL : (2236 / 1000 : ℝ) ≤ Real.sqrt 5 := by
    by_contra! h
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ Real.sqrt 5 + (2236 / 1000 : ℝ) by positivity)]
  have hU : Real.sqrt 5 ≤ (2237 / 1000 : ℝ) := by
    by_contra! h
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ Real.sqrt 5 + (2237 / 1000 : ℝ) by positivity)]
  have hc₁ := Real.cos_pi_div_five
  have hc₂ : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, hc₁]
    nlinarith only [hs]
  have h₁ : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, hc₂]
  have h₂ := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [hc₁] at h₂
  have h₂' : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    nlinarith only [hs, h₂]
  have h₃ : Real.sin (3 * Real.pi / 10) = (1 + Real.sqrt 5) / 4 := by
    rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, hc₁]
  have h₄ := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [hc₂] at h₄
  have h₄' : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    nlinarith only [hs, h₄]
  constructor
  · rw [h₁, abs_le]
    constructor <;> linarith only [hL, hU]
  constructor
  · rw [show 2 * Real.pi / 10 = Real.pi / 5 by ring,
      ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 588 / 1000), ← sq_le_sq]
    nlinarith only [h₂', hL]
  constructor
  · rw [h₃, abs_le]
    constructor <;> linarith only [hL, hU]
  · rw [show 4 * Real.pi / 10 = 2 * Real.pi / 5 by ring,
      ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 952 / 1000), ← sq_le_sq]
    nlinarith only [h₄', hU]

private theorem sinBound_correct (k : ℕ) : |Real.sin (Real.pi * (k : ℝ) / 10)| ≤ sinBound k := by
  let r := k % 10
  have hr : r < 10 := Nat.mod_lt _ (by decide)
  have he : Real.pi * (k : ℝ) / 10 = (r : ℝ) * Real.pi / 10 + (k / 10 : ℕ) * Real.pi := by
    have hk := Nat.mod_add_div k 10
    have hR : (r : ℝ) + 10 * ((k / 10 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk
    linarith only [congrArg (fun a : ℝ => Real.pi * a) hR]
  rw [he, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  change |Real.sin ((r : ℝ) * Real.pi / 10)| ≤ _
  have hE (j : ℕ) : Real.sin ((j : ℝ) * Real.pi / 10) =
      Real.sin ((10 - (j : ℝ)) * Real.pi / 10) := by
    rw [show (10 - (j : ℝ)) * Real.pi / 10 = Real.pi - (j : ℝ) * Real.pi / 10 by ring,
      Real.sin_pi_sub]
  unfold sinBound
  dsimp only [r] at hr ⊢
  generalize k % 10 = r at hr ⊢
  rcases sinBound_aux with ⟨h₁, h₂, h₃, h₄⟩
  interval_cases r
  · norm_num
  · simpa using h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact Real.abs_sin_le_one _
  · rw [hE 6]; norm_num at h₄ ⊢; exact h₄
  · rw [hE 7]; norm_num at h₃ ⊢; exact h₃
  · rw [hE 8]; norm_num at h₂ ⊢; exact h₂
  · rw [hE 9]; norm_num at h₁ ⊢; exact h₁

private theorem cube_tail_step (n : ℕ) (hn : 0 < n) :
    1 / ((n : ℝ) + 1)^3 ≤ 1 / (2 * (n : ℝ)^2) - 1 / (2 * ((n : ℝ)+1)^2) := by
  have hR : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  nlinarith only [hR, sq_nonneg (n : ℝ)]

private theorem cube_tail (a b : ℕ) (ha : 0 < a) :
    (∑ j ∈ range b, 1 / ((a : ℝ) + (j : ℝ) + 1)^3) ≤
      1 / (2 * (a : ℝ)^2) - 1 / (2 * ((a : ℝ)+(b : ℝ))^2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := cube_tail_step (a+b) (by omega)
    push_cast at h
    rw [← add_assoc (a : ℝ) (b : ℝ) 1]
    linarith only [ih, h]

private theorem coefficient_sum_positive :
    (∑ j ∈ range 189, (|Real.sin (Real.pi * ((j : ℝ) + 1) / 10)| /
      (Real.pi * ((j : ℝ) + 1)))^3) ≤ (31/4000 - (1/10)^3) / 2 := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by convert Real.pi_gt_d2 using 1; norm_num
  have hcmp (j : ℕ) : |Real.sin (Real.pi * ((j : ℝ) + 1) / 10)| /
      (Real.pi * ((j : ℝ) + 1)) ≤ sinBound (j+1) / ((314/100) * ((j : ℝ) + 1)) := by
    have h := sinBound_correct (j+1)
    push_cast at h
    exact div_le_div₀ ((abs_nonneg _).trans h) h (by positivity) (by gcongr)
  have hcmp' (j : ℕ) : |Real.sin (Real.pi * ((j : ℝ) + 1) / 10)| /
      (Real.pi * ((j : ℝ) + 1)) ≤ 1 / ((314/100) * ((j : ℝ) + 1)) :=
    div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) (by gcongr)
  have hcut : (∑ j ∈ range 40, (sinBound (j+1) / ((314/100) * ((j : ℝ) + 1)))^3)
      ≤ (38619 / 10000000 : ℝ) - (1/10)^3 / 2 := by
    norm_num [Finset.sum_range_succ, sinBound]
  rw [show 189 = 40 + 149 by decide, Finset.sum_range_add]
  have ha := Finset.sum_le_sum (s := range 40) (fun j _ =>
    pow_le_pow_left₀ (by positivity : 0 ≤ |Real.sin (Real.pi * ((j : ℝ)+1)/10)| /
      (Real.pi * ((j : ℝ)+1))) (hcmp j) 3)
  have hb := Finset.sum_le_sum (s := range 149) (fun j _ =>
    pow_le_pow_left₀ (by positivity : 0 ≤ |Real.sin (Real.pi * (((40+j : ℕ) : ℝ)+1)/10)| /
      (Real.pi * (((40+j : ℕ) : ℝ)+1))) (hcmp' (40+j)) 3)
  have htail := cube_tail 40 149 (by decide)
  simp only [Nat.cast_ofNat] at htail
  have hb' : (∑ j ∈ range 149, (1 / ((314/100 : ℝ) * (((40+j : ℕ) : ℝ)+1)))^3)
      = ((314/100 : ℝ)^3)⁻¹ * ∑ j ∈ range 149, 1 / ((40 : ℝ)+(j : ℝ)+1)^3 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    simp only [div_pow, mul_pow, one_div, mul_inv, inv_pow]
  rw [hb'] at hb
  have htail' := htail.trans (show 1 / (2*(40:ℝ)^2) - 1/(2*(40+149:ℝ)^2) ≤ 1/3200 by norm_num)
  have hfac := mul_le_mul_of_nonneg_left htail' (by norm_num : 0 ≤ (((314/100 : ℝ)^3)⁻¹))
  have hK : (((314/100 : ℝ)^3)⁻¹) = 125000/3869893 := by norm_num
  rw [hK] at hb hfac
  linarith only [ha, hb, hcut, hfac]

end

noncomputable section
/-! ## Specialization to the modular grid -/

private theorem arc_coefficients_cubic :
    (∑ k ∈ band, ‖(arcVCoeff k : ℂ)‖ ^ 3) ≤ 31 / 4000 := by
  rw [sum_band]
  simp only [arcVCoeff_neg, arcVCoeff_zero, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/10)]
  have h (j : ℕ) (hj : j ∈ range 189) :
      |arcVCoeff ((j : ℤ) + 1)| ^ 3 ≤
        (|Real.sin (Real.pi * ((j : ℝ)+1) / 10)| / (Real.pi * ((j : ℝ)+1))) ^ 3 := by
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hh := arcVCoeff_pos_bound (j+1) (by omega) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
    push_cast at hh
    exact hh
  have H := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib]
  linarith only [H, coefficient_sum_positive]

private theorem mode_eq_phase {p : ℕ} [NeZero p] (w l : ZMod p) (k : ℤ) :
    ZMod.stdAddChar ((k : ZMod p) * w * l) =
      ePhase ((k : ℝ) * (((l*w).val : ℝ)/(p : ℝ))) := by
  have hm : ((k : ZMod p) * w * l) = ((k * ((l*w).val : ℤ) : ℤ) : ZMod p) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    ac_rfl
  rw [hm, ZMod.stdAddChar_coe, ePhase]
  congr 1
  push_cast
  ring

private theorem series_eq_arcPoly {p : ℕ} [NeZero p] (w : ZMod p) (r : ℝ)
    (b : ℤ → ℝ) (l : ZMod p) :
    series w (fun k => (b k.val : ℂ) * ePhase ((k.val : ℝ)*r)) l =
      ∑ k ∈ band, (b k : ℂ) * ePhase ((k : ℝ)*(r + ((l*w).val : ℝ)/(p : ℝ))) := by
  let F (k : ℤ) : ℂ := (b k : ℂ) * ePhase ((k : ℝ)*r) *
    ZMod.stdAddChar ((k : ZMod p) * w * l)
  change (∑ k : Frequency, F k.val) = _
  have hsum : (∑ k ∈ band, F k) = ∑ k : Frequency, F k.val :=
    Finset.sum_subtype band (p := fun k : ℤ => k ∈ band) (fun _ => Iff.rfl) F
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [F]
  rw [mode_eq_phase, mul_add, ePhase_add, mul_assoc]

private theorem closed_arc_certificate (p : ℕ) [Fact p.Prime] [NeZero p] (_ : 400 < p)
    (w : ZMod p) (_ : w ≠ 0) (a : ℝ) :
    ∃ (V Q : ZMod p → ℝ) (c d : Frequency → ℂ),
      (∀ l, 0 ≤ V l ∧ V l ≤ 1) ∧
      (∀ l, |badInd (a + ((l * w).val : ℝ) / (p : ℝ)) - V l| ≤ Q l) ∧
      (∀ l, (V l : ℂ) = series w c l) ∧ (∀ l, (Q l : ℂ) = series w d l) ∧
      c ⟨0, by decide⟩ = 1 / 10 ∧ d ⟨0, by decide⟩ = 1 / 190 ∧
      (∑ k, ‖c k‖ ^ 3) ≤ 31 / 4000 := by
  classical
  let x (l : ZMod p) := a + ((l*w).val : ℝ) / (p : ℝ)
  refine ⟨fun l => arcV 190 19 (x l - 1/20), fun l => arcQ 190 19 (x l - 1/20),
    fun k => (arcVCoeff k.val : ℂ) * ePhase ((k.val : ℝ)*a),
    fun k => (arcQCoeff k.val : ℂ) * ePhase ((k.val : ℝ)*a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact ⟨(arc_certificate_point (x l)).1, (arc_certificate_point (x l)).2.1⟩
  · intro l
    change |badInd (x l) - arcV 190 19 (x l - 1/20)| ≤ _
    have he := (arc_certificate_point (x l)).2.2
    by_cases h : arcBad (x l)
    · simp only [badInd, ite_eq_left h]
      change Int.fract (x l) ≤ 1/20 ∨ 19/20 ≤ Int.fract (x l) at h
      rwa [ite_eq_left h] at he
    · simp only [badInd, ite_eq_right h]
      change ¬ (Int.fract (x l) ≤ 1/20 ∨ 19/20 ≤ Int.fract (x l)) at h
      rwa [ite_eq_right h] at he
  · intro l
    rw [series_eq_arcPoly, arcV_expansion]
  · intro l
    rw [series_eq_arcPoly, arcQ_expansion]
  · simp only [arcVCoeff_zero, Int.cast_zero, zero_mul, ePhase_zero, mul_one,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  · simp only [arcQCoeff_zero, Int.cast_zero, zero_mul, ePhase_zero, mul_one,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  · simp only [norm_mul, norm_ePhase, mul_one]
    have hsum : (∑ k ∈ band, ‖(arcVCoeff k : ℂ)‖ ^ 3) =
        ∑ k : Frequency, ‖(arcVCoeff k.val : ℂ)‖ ^ 3 :=
      Finset.sum_subtype band (p := fun k : ℤ => k ∈ band) (fun _ => Iff.rfl)
        (fun k => ‖(arcVCoeff k : ℂ)‖ ^ 3)
    rw [← hsum]
    exact arc_coefficients_cubic

end
end Conjectures.LonelyRunner

theorem Conjectures.LonelyRunner.TwoSupportRelationComponents : (by
  classical
  exact ∀ (p : ℕ), p.Prime → ∀ (hp : 400 < p),
    letI : NeZero p := ⟨by omega⟩
    ∀ (u : Fin 11 → ZMod p) (z : Fin 11 → ℝ), (∀ i, u i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let good : Finset (ZMod p) := Finset.univ.filter (fun l =>
      ∀ i, (1 : ℝ) / 20 < ρ (z i + ((l * u i).val : ℝ) / (p : ℝ)))
    let edge : Fin 11 → Fin 11 → Prop := fun i j =>
      i ≠ j ∧ ∃ (a b : ℤ), a ≠ 0 ∧ b ≠ 0 ∧ a.natAbs ≤ 378 ∧
        b.natAbs ≤ 378 ∧ (a : ZMod p) * u i + (b : ZMod p) * u j = 0
    let two : Prop := ∃ i j : Fin 11, ∀ k : Fin 11,
      Relation.ReflTransGen edge i k ∨ Relation.ReflTransGen edge j k
    let short : Prop := ∃ h : Fin 9 → Fin 11 → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
      ∀ i, (∀ j, (h i j).natAbs ≤ 378) ∧
        (Finset.univ.filter (fun j => h i j ≠ 0)).card = 2 ∧
        (∑ j, (h i j : ZMod p) * u j) = 0
    (good.card = 0 → two ∧ short) ∧
    (¬ two → 379 ^ 2 ≤ p ∧
      1 / 4000 - 11 / (p : ℝ) ≤ (good.card : ℝ) / (p : ℝ))) := by
  exact Conjectures.LonelyRunner.TwoSupportRelationComponents.ofClosedArcCertificate
    Conjectures.LonelyRunner.closed_arc_certificate
