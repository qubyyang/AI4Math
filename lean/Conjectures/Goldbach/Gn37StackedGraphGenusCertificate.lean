import Mathlib

theorem Conjectures.Goldbach.Gn37StackedGraphGenusCertificate : (∀ (a b c : ℕ), a < b → b < c → a + b = 300 → b + c = 420 → a + c = 360 → c - a = 120 → Even a → b % 30 = 0 → a + b + c = 540 → a < b ∧ b < c ∧ a + b = 300 ∧ b + c = 420 ∧ a + c = 360 ∧ c - a = 120 ∧ Even a ∧ b % 30 = 0 ∧ a + b + c = 540) := by
  intro a b c h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
