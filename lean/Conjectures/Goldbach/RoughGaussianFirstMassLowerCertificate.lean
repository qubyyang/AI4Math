import Mathlib

theorem Conjectures.Goldbach.RoughGaussianFirstMassLowerCertificate : (∀ (N p m x y : ℕ), Even N → 4 ≤ N → N < 4 * p → 4 * p < 3 * N → 1 < m → Odd m → 0 < x → x < y → x ^ 2 + y ^ 2 = m → p < N ∧ x ^ 2 < m ∧ y ^ 2 < m ∧ 0 < m ∧ (1 : ℝ) / 4 < (p : ℝ) / (N : ℝ) ∧ (p : ℝ) / (N : ℝ) < 3 / 4 ∧ (1 : ℝ) < 61 / 50 ∧ (61 / 50 : ℝ) < 2 ∧ Odd m) := by
  intro N p m x y hNeven hN4 hNp hpN hm1 hmodd hx0 hxy hm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨by omega, by nlinarith, by nlinarith, by omega, ?_, ?_, by norm_num, by norm_num, hmodd⟩
  · rw [div_lt_div_iff₀ (by norm_num) hNpos]
    exact_mod_cast (by omega : 1 * N < p * 4)
  · rw [div_lt_div_iff₀ hNpos (by norm_num)]
    exact_mod_cast (by omega : p * 4 < 3 * N)
