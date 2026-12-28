import Mathlib

theorem Conjectures.Goldbach.Chi4StaggeredSieveUniformMarginCertificate : (∀ (N p k q : ℕ) (c : ℝ), Even N → 4 ≤ N → N ≤ 3 * p → 3 * p ≤ 2 * N → (N - p) % 4 = 3 → 1 ≤ k → N < q ^ 3 → 0 < c → p ≤ N ∧ (N - p) % 4 = 3 ∧ 20 * k - 1 < 30 * k ∧ 0 < c * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ∧ (1 : ℝ) / 3 ≤ (p : ℝ) / (N : ℝ) ∧ (p : ℝ) / (N : ℝ) ≤ 2 / 3 ∧ 0 < Real.log (N : ℝ) ∧ 1 ≤ k ∧ N < q ^ 3) := by
  intro N p k q c _ hN4 hNp1 hNp2 hmod hk hq hc
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNp1' : (N : ℝ) ≤ 3 * (p : ℝ) := by exact_mod_cast hNp1
  have hNp2' : 3 * (p : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hNp2
  refine ⟨by omega, hmod, by omega, by positivity, ?_, ?_, hlog, hk, hq⟩
  · rw [div_le_div_iff₀ (by norm_num) hNpos]
    linarith
  · rw [div_le_div_iff₀ hNpos (by norm_num)]
    linarith
