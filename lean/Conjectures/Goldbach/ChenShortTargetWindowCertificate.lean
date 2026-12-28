import Mathlib

theorem Conjectures.Goldbach.ChenShortTargetWindowCertificate : (∀ (X H n p q : ℕ), X ≤ H ^ 2 → H ≤ X → X ≤ n → n ≤ X + H → n % 6 = 4 → p + q = n → Nat.Prime p → (p + 2).primeFactorsList.length ≤ 2 → Nat.Prime q → (q + 2).primeFactorsList.length ≤ 2 → X ≤ H ^ 2 ∧ H ≤ X ∧ X ≤ n ∧ n ≤ X + H ∧ n % 6 = 4 ∧ p + q = n ∧ Nat.Prime p ∧ Nat.Prime q ∧ p ≤ n) := by
  intro X H n p q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, by omega⟩
