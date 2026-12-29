import Mathlib

theorem Conjectures.Goldbach.TmGoldbach14BlankSearchOrchard : (∀ (p q : ℕ), (26 * p + 37 * q = 1604985 ∧ 0 + p = p ∧ p < q ∧ Nat.Prime p ∧ p % 107 = 50 ∧ p + q = 50932) → 0 + p = p ∧ p + q = 50932 ∧ p % 107 = 50 ∧ Nat.Prime p ∧ 26 * p + 37 * q = 1604985 ∧ p < q) := by
  intro p q h1
  exact ⟨h1.2.1, h1.2.2.2.2.2, h1.2.2.2.2.1, h1.2.2.2.1, h1.1, h1.2.2.1⟩
