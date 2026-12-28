import Mathlib

theorem Conjectures.Goldbach.BlueDyadicRoughDampedMarginCertificate : (∀ (k p : ℕ) (δ : ℝ), 0 < δ → Nat.Prime p → 2 ^ k < 3 * p → 3 * p < 2 * 2 ^ k → 1 < 2 ^ k - p → 2 ^ k < (2 ^ k - p).minFac ^ 5 → Nat.Prime p ∧ p < 2 ^ k ∧ 2 ^ k < 3 * p ∧ 3 * p < 2 * 2 ^ k ∧ 1 < 2 ^ k - p ∧ 2 ^ k < (2 ^ k - p).minFac ^ 5 ∧ 0 < 1 / 64 + δ ∧ -(1 / 64 + δ) < 0 ∧ |(-1 / 4 : ℝ) ^ ArithmeticFunction.cardFactors (2 ^ k - p)| ≤ 1) := by
  intro k p δ hδ hp h1 h2 h3 h4
  refine ⟨hp, by omega, h1, h2, h3, h4, by linarith, by linarith, ?_⟩
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (by norm_num)
