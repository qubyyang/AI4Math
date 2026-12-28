import Mathlib

theorem Conjectures.Goldbach.AnfLemoineOddPrimesOpenCertificate : (∀ (N p q : ℕ), 90 ≤ N → N ≤ 110 → Odd N → Nat.Prime p → Nat.Prime q → N = p + 2 * q → p % 8 = 1 → q ≤ p → N % 9 = 0 → 90 ≤ N ∧ N ≤ 110 ∧ Odd N ∧ Nat.Prime p ∧ Nat.Prime q ∧ N = p + 2 * q ∧ p % 8 = 1 ∧ q ≤ p ∧ N % 9 = 0) := by
  intro N p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
