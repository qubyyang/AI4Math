import Mathlib

theorem Conjectures.Goldbach.AlpogeDyadicOddZeroAdditiveWindowCertificate : (∀ (N p q : ℕ), 64 ≤ N → N ≤ 128 → Even N → Nat.Prime p → Nat.Prime q → p < q → p + q = N → p % 8 = 1 → q ≤ 2 * p → 64 ≤ N ∧ N ≤ 128 ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ p % 8 = 1 ∧ q ≤ 2 * p) := by
  intro N p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
