import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreKuhnRichertWeightExactPrPositivity : (letI := Classical.propDecidable;
∀ (n r : ℕ) (y : ℝ),
  2 ≤ n → Squarefree n → 1 ≤ r → 2 ≤ y →
  let w : ℝ := 1 - ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < y),
    (1 - Real.log (p : ℝ) / Real.log y);
  (w ≤ 1 - (n.primeFactors.card : ℝ) + Real.log (n : ℝ) / Real.log y) ∧
  ((n : ℝ) < y ^ r → 0 < w → n.primeFactors.card ≤ r)) := by
  intro n r y hn2 hsq _ hy w
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hn2)
  have hypos : 0 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hlogn : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← hprod]
      rw [Nat.cast_prod]
    rw [hcast, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfull :
      1 - (n.primeFactors.card : ℝ) + Real.log (n : ℝ) / Real.log y =
        1 - ∑ p ∈ n.primeFactors, (1 - Real.log (p : ℝ) / Real.log y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← hlogn]
    ring
  let F_lt : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => (p : ℝ) < y) (fun _ => Classical.propDecidable _) n.primeFactors
  let F_ge : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => ¬ ((p : ℝ) < y)) (fun _ => Classical.propDecidable _) n.primeFactors
  have hdisj : Disjoint F_lt F_ge := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h2).2
      ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h1).2
  have hunion : F_lt ∪ F_ge = n.primeFactors := by
    ext p
    simp only [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).1
      · exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).1
    · intro hp
      by_cases hlt : (p : ℝ) < y
      · exact Or.inl ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hp, hlt⟩)
      · exact Or.inr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hp, hlt⟩)
  have hge_nonpos : ∑ p ∈ F_ge, (1 - Real.log (p : ℝ) / Real.log y) ≤ 0 := by
    refine Finset.sum_nonpos fun p hp => ?_
    have hpy : y ≤ (p : ℝ) := le_of_not_gt
      ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hp).2
    have hlogp : Real.log y ≤ Real.log (p : ℝ) := Real.log_le_log hypos hpy
    have hdiv : 1 ≤ Real.log (p : ℝ) / Real.log y := (one_le_div hlogy).mpr hlogp
    linarith
  have hpart1 : w ≤ 1 - (n.primeFactors.card : ℝ) + Real.log (n : ℝ) / Real.log y := by
    rw [hfull, ← hunion, Finset.sum_union hdisj]
    change 1 - ∑ p ∈ F_lt, (1 - Real.log (p : ℝ) / Real.log y) ≤ _
    linarith
  refine ⟨hpart1, fun hnyr hwpos => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have hlog_lt : Real.log (n : ℝ) < (r : ℝ) * Real.log y := by
    have h := Real.log_lt_log hn_pos hnyr
    rwa [Real.log_pow] at h
  have hdiv_lt : Real.log (n : ℝ) / Real.log y < (r : ℝ) := (div_lt_iff₀ hlogy).mpr hlog_lt
  have hcard_lt_real : (n.primeFactors.card : ℝ) < (r : ℝ) + 1 := by linarith
  have hcard_lt : n.primeFactors.card < r + 1 := by exact_mod_cast hcard_lt_real
  exact Nat.lt_succ_iff.mp hcard_lt
