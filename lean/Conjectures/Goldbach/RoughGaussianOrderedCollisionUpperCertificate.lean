import Mathlib

theorem Conjectures.Goldbach.RoughGaussianOrderedCollisionUpperCertificate : (∀ (N p a b : ℕ), Even N → 4 ≤ N → N < 4 * p → 4 * p < 3 * N → a = b + 1 → 1 ≤ b → p < N ∧ b < a ∧ 0 < b ∧ a * (a - 1) = a * b ∧ 0 < a * b ∧ (1 : ℝ) / 4 < (p : ℝ) / (N : ℝ) ∧ (p : ℝ) / (N : ℝ) < 3 / 4 ∧ (1 : ℝ) < 29 / 25 ∧ (29 / 25 : ℝ) < 2) := by
  intro N p a b _hEven hN4 hN4p h4p3N ha hb
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [show a - 1 = b by omega]
  · nlinarith
  · rw [div_lt_div_iff₀ (by norm_num) hNpos]
    have h : (N : ℝ) < 4 * (p : ℝ) := by exact_mod_cast hN4p
    linarith
  · rw [div_lt_div_iff₀ hNpos (by norm_num)]
    have h : 4 * (p : ℝ) < 3 * (N : ℝ) := by exact_mod_cast h4p3N
    linarith
