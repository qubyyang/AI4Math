import Mathlib

theorem Conjectures.Goldbach.ChenTwoFactorWindowsCertificate : (∀ (n p q a b c d : ℕ), n % 6 = 4 → p + q = n → Nat.Prime p → Nat.Prime q → Nat.Prime a → Nat.Prime b → a * b = p + 2 → a ^ 5 ≤ p + 2 → p + 2 ≤ a ^ 6 → Nat.Prime c → Nat.Prime d → c * d = q + 2 → c ^ 5 ≤ q + 2 → q + 2 ≤ c ^ 6 → n % 6 = 4 ∧ p + q = n ∧ Nat.Prime p ∧ Nat.Prime q ∧ a * b = p + 2 ∧ c * d = q + 2 ∧ a ^ 5 ≤ p + 2 ∧ q + 2 ≤ c ^ 6 ∧ p ≤ n) := by
  intro n p q a b c d h1 h2 h3 h4 _ _ h5 h6 _ _ _ h7 _ h8
  refine ⟨h1, h2, h3, h4, h5, h7, h6, h8, by omega⟩
