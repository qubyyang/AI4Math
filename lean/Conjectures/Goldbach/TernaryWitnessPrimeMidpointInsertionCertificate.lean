import Mathlib

theorem Conjectures.Goldbach.TernaryWitnessPrimeMidpointInsertionCertificate : (∀ (N p q : ℕ), Even N → 0 < N → 18 * N ≤ 40 * p → 40 * p ≤ 19 * N → 5 * N ≤ 40 * q → 40 * q ≤ 6 * N → p < N ∧ q < p ∧ p + q < N ∧ 0 < N - p ∧ 0 < N - p - q ∧ Even N ∧ (9 : ℝ) / 20 ≤ (p : ℝ) / (N : ℝ) ∧ (q : ℝ) / (N : ℝ) ≤ 3 / 20 ∧ (0 : ℝ) < 1 / 10 ∧ (1 : ℝ) / 10 < 1) := by
  intro N p q hEven hN hp1 hp2 hq1 hq2
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hp1R : (18 : ℝ) * (N : ℝ) ≤ 40 * (p : ℝ) := by exact_mod_cast hp1
  have hq2R : (40 : ℝ) * (q : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast hq2
  refine ⟨by omega, by omega, by omega, by omega, by omega, hEven, ?_, ?_, by norm_num, by norm_num⟩
  · rw [div_le_div_iff₀ (by norm_num) hNpos]
    linarith
  · rw [div_le_div_iff₀ hNpos (by norm_num)]
    linarith
