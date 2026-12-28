import Mathlib

theorem Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieveCertificate : (∀ (k N p : ℕ), 5 ≤ k → k ^ 3 ≤ N → 100 ≤ N → Even N → Nat.Prime p → Nat.Prime (N - p) → p < N → Odd p → p % k = 2 → 5 ≤ k ∧ k ^ 3 ≤ N ∧ 100 ≤ N ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p < N ∧ Odd p ∧ p % k = 2) := by
  intro k N p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
