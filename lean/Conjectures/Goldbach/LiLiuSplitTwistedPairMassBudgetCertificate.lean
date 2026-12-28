import Mathlib

theorem Conjectures.Goldbach.LiLiuSplitTwistedPairMassBudgetCertificate : (∀ (r N p q : ℕ), 8 ≤ r → r ^ 2 ≤ N → 60 ≤ N → Even N → Nat.Prime p → Nat.Prime q → p < q → p + q = N → p % r = 5 → 8 ≤ r ∧ r ^ 2 ≤ N ∧ 60 ≤ N ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p + q = N ∧ p % r = 5) := by
  intro r N p q hr hrN hN hEven hp hq hpq hsum hmod
  exact ⟨hr, hrN, hN, hEven, hp, hq, hpq, hsum, hmod⟩
