import Mathlib

theorem Conjectures.Goldbach.BalancedChenPrimePairsCertificate : (∀ (n p q : ℕ), n % 6 = 4 → Nat.Prime p → Nat.Prime q → p + q = n → (p + 2).primeFactorsList.length ≤ 2 → (q + 2).primeFactorsList.length ≤ 2 → (p - q) ^ 2 ≤ n → (q - p) ^ 2 ≤ n → p + q = n ∧ (p + 2).primeFactorsList.length ≤ 2 ∧ (q + 2).primeFactorsList.length ≤ 2 ∧ (p - q) ^ 2 ≤ n ∧ (q - p) ^ 2 ≤ n ∧ p ≤ n ∧ q ≤ n ∧ n % 6 = 4 ∧ 0 < p) := by
  intro n p q hn hp hq hadd hp2 hq2 hpq hqp
  exact ⟨hadd, hp2, hq2, hpq, hqp, by omega, by omega, hn, hp.pos⟩
