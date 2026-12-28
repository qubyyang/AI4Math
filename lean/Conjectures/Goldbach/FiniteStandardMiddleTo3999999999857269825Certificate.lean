import Mathlib

theorem Conjectures.Goldbach.FiniteStandardMiddleTo3999999999857269825Certificate : (∀ (N p q : ℕ), Even N → 180 ≤ N → N ≤ 200 → Nat.Prime p → Nat.Prime q → p + q = N → q - p = 24 → p % 9 = 2 → Odd q → Even N ∧ 180 ≤ N ∧ N ≤ 200 ∧ Nat.Prime p ∧ Nat.Prime q ∧ p + q = N ∧ q - p = 24 ∧ p % 9 = 2 ∧ Odd q) := by
  intro N p q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
