import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

private lemma eq_zero_of_eval_eq_zero_on (p : Polynomial ℝ) (S : Finset ℝ)
    (hdeg : p.natDegree < S.card) (hroot : ∀ t ∈ S, p.eval t = 0) : p = 0 := by
  by_contra hp
  have hsub : S.val ⊆ p.roots := by
    intro t ht
    rw [Polynomial.mem_roots hp]
    exact hroot t ht
  have hle : S.card ≤ p.roots.card := by
    exact Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).2 hsub)
  have hroots : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

theorem Conjectures.Goldbach.ExplorepFMissingSampleAlias : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let X := A.image x
    B.Nonempty → ∀ J : Finset ℝ, J.card < X.card → (∀ t ∈ J, 0 < t) →
    ∃ u v : ℕ → ℝ, (∀ m ∈ A, 0 < u m ∧ 0 < v m) ∧
      (∀ t ∈ J, (∑ m ∈ A, u m/(t+x m)) = ∑ m ∈ A, v m/(t+x m)) ∧
      (∑ m ∈ B, u m) ≠ ∑ m ∈ B, v m) := by
  classical
  intro N _hN _hEven A B d x X hB J hJcard hJpos
  have hx_nonneg : ∀ m : ℕ, 0 ≤ x m := by
    intro m
    dsimp only [x]
    positivity
  have hX_nonneg : ∀ y ∈ X, 0 ≤ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, _hm, rfl⟩
    exact hx_nonneg m
  have ht_add_pos : ∀ t ∈ J, ∀ y ∈ X, 0 < t + y := by
    intro t ht y hy
    linarith [hJpos t ht, hX_nonneg y hy]
  have hB_zero : ∀ m ∈ B, x m = 0 := by
    intro m hm
    have hp : m.Prime := (Finset.mem_filter.mp hm).2
    have hemp : (Finset.Ico 2 m).filter (fun j => j ∣ m) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h2, hlt⟩, hdvd⟩
      rcases hp.eq_one_or_self_of_dvd j hdvd with rfl | rfl <;> omega
    have hd0 : d m = 0 := by simp [d, hemp]
    simp [x, hd0]
  rcases hB with ⟨b₀, hb₀⟩
  have hb₀A : b₀ ∈ A := (Finset.mem_filter.mp hb₀).1
  have hb₀x : x b₀ = 0 := hB_zero b₀ hb₀
  have h0X : (0 : ℝ) ∈ X := hb₀x ▸ Finset.mem_image_of_mem x hb₀A
  let Q : Polynomial ℝ := ∏ s ∈ J, (Polynomial.X - Polynomial.C s)
  let denom : ℝ → ℝ := fun y => ∏ z ∈ X.erase y, (z - y)
  let r : ℝ → ℝ := fun y => Q.eval (-y) / denom y
  let R : Polynomial ℝ :=
    ∑ y ∈ X, Polynomial.C (r y) * ∏ z ∈ X.erase y, (Polynomial.X + Polynomial.C z)
  have hQ_eval : ∀ t : ℝ, Q.eval t = ∏ s ∈ J, (t - s) := by
    intro t
    simp [Q, Polynomial.eval_prod]
  have hR_eval : ∀ t : ℝ, R.eval t = ∑ y ∈ X, r y * ∏ z ∈ X.erase y, (t + z) := by
    intro t
    change (Polynomial.evalRingHom t) R = _
    simp only [R, map_sum, map_mul, map_prod, map_add, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  have hdenom_ne : ∀ y : ℝ, denom y ≠ 0 := by
    intro y
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro z hz
    have hne : z ≠ y := (Finset.mem_erase.mp hz).1
    exact sub_ne_zero.mpr hne
  have hR_at_neg : ∀ y ∈ X, R.eval (-y) = Q.eval (-y) := by
    intro y hy
    rw [hR_eval (-y)]
    have hsingle : ∑ z ∈ X, r z * ∏ u ∈ X.erase z, (-y + u) =
        r y * ∏ u ∈ X.erase y, (-y + u) := by
      refine Finset.sum_eq_single y ?_ (fun h => absurd hy h)
      intro z _hz hne
      have hzero : ∏ u ∈ X.erase z, (-y + u) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hy⟩) ?_
        ring
      simp [hzero]
    rw [hsingle]
    have hprod_eq : ∏ u ∈ X.erase y, (-y + u) = denom y := by
      refine Finset.prod_congr rfl ?_
      intro u _hu
      ring
    rw [hprod_eq]
    exact div_mul_cancel₀ _ (hdenom_ne y)
  have hQ_deg : Q.natDegree ≤ J.card := by
    calc Q.natDegree
        ≤ ∑ s ∈ J, (Polynomial.X - Polynomial.C s).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _s ∈ J, 1 := by
          refine Finset.sum_le_sum ?_
          intro s _hs
          exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      _ = J.card := by simp
  have hR_deg : R.natDegree < X.card := by
    have hcard_pos : 0 < X.card := Finset.card_pos.mpr ⟨0, h0X⟩
    have hle : R.natDegree ≤ X.card - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le X _ ?_
      intro y hy
      calc (Polynomial.C (r y) * ∏ z ∈ X.erase y, (Polynomial.X + Polynomial.C z)).natDegree
          ≤ (∏ z ∈ X.erase y, (Polynomial.X + Polynomial.C z)).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ∑ z ∈ X.erase y, (Polynomial.X + Polynomial.C z).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _z ∈ X.erase y, 1 := by
            refine Finset.sum_le_sum ?_
            intro z _hz
            exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)
        _ = (X.erase y).card := by simp
        _ = X.card - 1 := Finset.card_erase_of_mem hy
    omega
  have hQR_eq : Q = R := by
    have hsub_deg : (Q - R).natDegree < (X.image Neg.neg).card := by
      rw [Finset.card_image_of_injective X neg_injective]
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le Q R) (max_lt (lt_of_le_of_lt hQ_deg hJcard) hR_deg)
    have hsub_zero : Q - R = 0 := by
      refine eq_zero_of_eval_eq_zero_on (Q - R) (X.image Neg.neg) hsub_deg ?_
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨y, hy, rfl⟩
      simp [hR_at_neg y hy]
    exact sub_eq_zero.mp hsub_zero
  have hr_sum_zero : ∀ t ∈ J, ∑ y ∈ X, r y / (t + y) = 0 := by
    intro t ht
    have hQ0 : Q.eval t = 0 := by
      rw [hQ_eval t]
      exact Finset.prod_eq_zero ht (sub_self t)
    have hR0 : R.eval t = 0 := hQR_eq ▸ hQ0
    rw [hR_eval t] at hR0
    have hmul : (∏ z ∈ X, (t + z)) * (∑ y ∈ X, r y / (t + y)) =
        ∑ y ∈ X, r y * ∏ z ∈ X.erase y, (t + z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y hy
      rw [← Finset.mul_prod_erase X (fun z => t + z) hy]
      have hne : t + y ≠ 0 := ne_of_gt (ht_add_pos t ht y hy)
      field_simp [hne]
    have hprod_ne : ∏ z ∈ X, (t + z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun z hz => ne_of_gt (ht_add_pos t ht z hz))
    rw [← hmul] at hR0
    exact (mul_eq_zero.mp hR0).resolve_left hprod_ne
  have hr0_ne : r 0 ≠ 0 := by
    have hQ_zero_ne : Q.eval 0 ≠ 0 := by
      rw [hQ_eval 0]
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro s hs
      linarith [hJpos s hs]
    exact div_ne_zero (by simpa using hQ_zero_ne) (hdenom_ne 0)
  let rep : ℝ → ℕ := fun y =>
    if y = 0 then b₀ else if h : y ∈ X then (Finset.mem_image.mp h).choose else 0
  have hrep_spec : ∀ y ∈ X, rep y ∈ A ∧ x (rep y) = y := by
    intro y hy
    by_cases h0 : y = 0
    · subst h0
      simp [rep, hb₀A, hb₀x]
    · simp only [rep, h0, ↓reduceIte, hy, ↓reduceDIte]
      exact (Finset.mem_image.mp hy).choose_spec
  have hrep0 : rep 0 = b₀ := by simp [rep]
  let S : Finset ℕ := X.image rep
  let δ : ℕ → ℝ := fun m => if m ∈ S then r (x m) else 0
  have hδ_fiber : ∀ y ∈ X, ∑ m ∈ A.filter (fun m => x m = y), δ m = r y := by
    intro y hy
    have hmem : rep y ∈ A.filter (fun m => x m = y) :=
      Finset.mem_filter.mpr (hrep_spec y hy)
    have hsingle : ∑ m ∈ A.filter (fun m => x m = y), δ m = δ (rep y) := by
      refine Finset.sum_eq_single (rep y) ?_ (fun h => absurd hmem h)
      intro m hm hne
      have hnotS : m ∉ S := by
        intro hmS
        rcases Finset.mem_image.mp hmS with ⟨z, hz, rfl⟩
        have hzx : z = y := by
          have h1 := (hrep_spec z hz).2
          have h2 := (Finset.mem_filter.mp hm).2
          exact h1.symm.trans h2
        exact hne (congrArg rep hzx)
      simp [δ, hnotS]
    rw [hsingle]
    have hrepS : rep y ∈ S := Finset.mem_image_of_mem rep hy
    simp [δ, hrepS, (hrep_spec y hy).2]
  have hδ_B : ∑ m ∈ B, δ m = r 0 := by
    have hsingle : ∑ m ∈ B, δ m = δ b₀ := by
      refine Finset.sum_eq_single b₀ ?_ (fun h => absurd hb₀ h)
      intro m hm hne
      have hnotS : m ∉ S := by
        intro hmS
        rcases Finset.mem_image.mp hmS with ⟨z, hz, rfl⟩
        have hz0 : z = 0 := by
          have h1 := (hrep_spec z hz).2
          have h2 := hB_zero (rep z) hm
          exact h1.symm.trans h2
        exact hne (by rw [hz0, hrep0])
      simp [δ, hnotS]
    rw [hsingle]
    have hb₀S : b₀ ∈ S := hrep0 ▸ Finset.mem_image_of_mem rep h0X
    simp [δ, hb₀S, hb₀x]
  let M : ℝ := 1 + ∑ y ∈ X, |r y|
  have hsum_abs_nonneg : 0 ≤ ∑ y ∈ X, |r y| :=
    Finset.sum_nonneg (fun y _ => abs_nonneg (r y))
  refine ⟨fun m => M + δ m, fun _ => M, ?_, ?_, ?_⟩
  · intro m hm
    refine ⟨?_, by linarith⟩
    by_cases hmS : m ∈ S
    · have hxX : x m ∈ X := Finset.mem_image_of_mem x hm
      have hle : |r (x m)| ≤ ∑ y ∈ X, |r y| :=
        Finset.single_le_sum (fun y _ => abs_nonneg (r y)) hxX
      have hneg : -|r (x m)| ≤ r (x m) := neg_abs_le (r (x m))
      simp only [δ, hmS, ↓reduceIte, M]
      linarith
    · simp only [δ, hmS, ↓reduceIte, M]
      linarith
  · intro t ht
    have hdiff : (∑ m ∈ A, (M + δ m) / (t + x m)) - (∑ m ∈ A, M / (t + x m)) =
        ∑ m ∈ A, δ m / (t + x m) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro m _hm
      ring
    have hgrp : ∑ m ∈ A, δ m / (t + x m) = ∑ y ∈ X, r y / (t + y) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := X) (g := x)
        (f := fun m => δ m / (t + x m)) (fun m hm => Finset.mem_image_of_mem x hm)]
      refine Finset.sum_congr rfl ?_
      intro y hy
      calc ∑ m ∈ A.filter (fun m => x m = y), δ m / (t + x m)
          = ∑ m ∈ A.filter (fun m => x m = y), δ m / (t + y) := by
              refine Finset.sum_congr rfl ?_
              intro m hm
              rw [(Finset.mem_filter.mp hm).2]
        _ = (∑ m ∈ A.filter (fun m => x m = y), δ m) / (t + y) := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
        _ = r y / (t + y) := by
              rw [hδ_fiber y hy]
    have hzero : (∑ m ∈ A, (M + δ m) / (t + x m)) - (∑ m ∈ A, M / (t + x m)) = 0 := by
      rw [hdiff, hgrp, hr_sum_zero t ht]
    linarith
  · intro heq
    have hdiff : (∑ m ∈ B, (M + δ m)) - (∑ m ∈ B, M) = ∑ m ∈ B, δ m := by
      rw [← Finset.sum_sub_distrib]
      simp
    rw [heq, sub_self, hδ_B] at hdiff
    exact hr0_ne hdiff.symm
