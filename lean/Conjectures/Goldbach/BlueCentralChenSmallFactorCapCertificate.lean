import Mathlib

theorem Conjectures.Goldbach.BlueCentralChenSmallFactorCapCertificate : (∀ (N p q : ℕ), Even N → 4 ≤ N → q = (N - p).minFac → Nat.Prime p → N ≤ 4 * p → 4 * p ≤ 3 * N → Nat.Prime q → Nat.Prime ((N - p) / q) → N < q ^ 6 → q ^ 4 ≤ N → (1 : ℝ) / 4 ≤ (p : ℝ) / (N : ℝ) ∧ (p : ℝ) / (N : ℝ) ≤ 3 / 4 ∧ q ^ 4 ≤ N ∧ N < q ^ 6 ∧ Nat.Prime q ∧ Nat.Prime ((N - p) / q) ∧ p ≤ N ∧ (0 : ℝ) < 5 / 8 ∧ (5 / 8 : ℝ) < 1) := by
  intro N p q _ hN4 _ _ hp_lo hp_hi hq hq' hN_lt hq4
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h_lo : (N : ℝ) ≤ 4 * (p : ℝ) := by exact_mod_cast hp_lo
  have h_hi : 4 * (p : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hp_hi
  refine ⟨?_, ?_, hq4, hN_lt, hq, hq', by omega, by norm_num, by norm_num⟩
  · rw [div_le_div_iff₀ (by norm_num) hN_pos]; linarith
  · rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
