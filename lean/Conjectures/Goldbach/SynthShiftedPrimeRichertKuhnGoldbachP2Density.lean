import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

private lemma richert_p2_pointwise {m : ℕ} {y : ℝ}
    (hm2 : 2 ≤ m) (hmsf : Squarefree m) (hy : 2 ≤ y) (hmy : (m : ℝ) < y ^ (2 : ℕ)) :
    (1 - ∑ r ∈ @Finset.filter ℕ (fun r : ℕ => (r : ℝ) < y) (fun _ => Classical.propDecidable _) m.primeFactors,
        (1 - Real.log (r : ℝ) / Real.log y)) ≤
      if m.primeFactors.card ≤ 2 then (1 : ℝ) else 0 := by
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  set P := m.primeFactors
  set P_lt := @Finset.filter ℕ (fun r : ℕ => (r : ℝ) < y) (fun _ => Classical.propDecidable _) P
  by_cases hcard : P.card ≤ 2
  · simp only [hcard, ↓reduceIte]
    have hsum_nn : 0 ≤ ∑ r ∈ P_lt, (1 - Real.log (r : ℝ) / Real.log y) := by
      refine Finset.sum_nonneg fun r hr => ?_
      simp only [P_lt, Finset.mem_filter] at hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.prime_of_mem_primeFactors hr.1).pos
      have hlog_le : Real.log (r : ℝ) ≤ Real.log y := Real.log_le_log hr_pos hr.2.le
      have hdiv : Real.log (r : ℝ) / Real.log y ≤ 1 := (div_le_one hlogy_pos).2 hlog_le
      linarith
    linarith
  · simp only [hcard, ↓reduceIte]
    have hcard3 : (3 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (show 3 ≤ P.card by omega)
    have hsum_le :
        ∑ r ∈ P, (1 - Real.log (r : ℝ) / Real.log y) ≤
        ∑ r ∈ P_lt, (1 - Real.log (r : ℝ) / Real.log y) := by
      have hsub : P_lt ⊆ P := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hsub]
      have hnonpos : ∑ r ∈ P \ P_lt, (1 - Real.log (r : ℝ) / Real.log y) ≤ 0 := by
        refine Finset.sum_nonpos fun r hr => ?_
        rw [Finset.mem_sdiff] at hr
        simp only [P_lt, Finset.mem_filter, not_and, not_lt] at hr
        have hy_le : y ≤ (r : ℝ) := hr.2 hr.1
        have hlog_ge : Real.log y ≤ Real.log (r : ℝ) := Real.log_le_log hy_pos hy_le
        have hdiv : 1 ≤ Real.log (r : ℝ) / Real.log y := (one_le_div hlogy_pos).2 hlog_ge
        linarith
      linarith
    have hlog_prod : ∑ r ∈ P, Real.log (r : ℝ) = Real.log (m : ℝ) := by
      have hne : ∀ r ∈ P, (r : ℝ) ≠ 0 := fun r hr =>
        (Nat.cast_pos.2 (Nat.prime_of_mem_primeFactors hr).pos).ne'
      rw [← Real.log_prod hne, ← Nat.cast_prod]
      exact congrArg (fun n : ℕ => Real.log (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hmsf)
    have hsum_eval :
        ∑ r ∈ P, (1 - Real.log (r : ℝ) / Real.log y) =
        (P.card : ℝ) - Real.log (m : ℝ) / Real.log y := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.sum_div, hlog_prod]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hlogm_lt : Real.log (m : ℝ) < 2 * Real.log y := by
      calc Real.log (m : ℝ) < Real.log (y ^ (2 : ℕ)) := Real.log_lt_log hm_pos hmy
        _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
    have hdiv_lt : Real.log (m : ℝ) / Real.log y < 2 := (div_lt_iff₀ hlogy_pos).2 hlogm_lt
    linarith

theorem Conjectures.Goldbach.SynthShiftedPrimeRichertKuhnGoldbachP2Density : (letI := Classical.propDecidable;
∀ (N : ℕ) (y c₀ : ℝ),
  16 ≤ N → 2 ∣ N → 2 ≤ y → (N : ℝ) < y ^ (2 : ℕ) → 0 < c₀ →
  let A_sf : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧ Squarefree (N - p));
  c₀ * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
    (∑ p ∈ A_sf,
      (1 - ∑ r ∈ (N - p).primeFactors.filter (fun r : ℕ => (r : ℝ) < y),
        (1 - Real.log (r : ℝ) / Real.log y))) →
  c₀ * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
    ((A_sf.filter (fun p : ℕ => (N - p).primeFactors.card ≤ 2)).card : ℝ)) := by
  intro N y c₀ _ _ hy hNy _ A_sf hlb
  refine le_trans hlb ?_
  have hsum_le :
      (∑ p ∈ A_sf,
        (1 - ∑ r ∈ @Finset.filter ℕ (fun r : ℕ => (r : ℝ) < y) (fun _ => Classical.propDecidable _) (N - p).primeFactors,
          (1 - Real.log (r : ℝ) / Real.log y))) ≤
      ∑ p ∈ A_sf, if (N - p).primeFactors.card ≤ 2 then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [A_sf, Finset.mem_filter, Finset.mem_Ico] at hp
    have hlt : ((N - p : ℕ) : ℝ) < y ^ (2 : ℕ) := by
      have hle : ((N - p : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.sub_le N p)
      exact lt_of_le_of_lt hle hNy
    exact richert_p2_pointwise hp.2.2.1 hp.2.2.2 hy hlt
  refine le_trans hsum_le ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply le_of_eq
  congr 1
  congr 1
  ext p
  simp
