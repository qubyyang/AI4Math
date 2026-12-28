import Mathlib

theorem Conjectures.Goldbach.ChenCommonPrimeTwoTargetsCertificate : (∀ (X n p q : ℕ), X ≤ n → n ≤ 2 * X → n % 6 = 4 → p + q = n → Nat.Prime p → (p + 2).primeFactorsList.length ≤ 2 → Nat.Prime q → (q + 2).primeFactorsList.length ≤ 2 → Nat.Prime (q + 6) → (q + 6 + 2).primeFactorsList.length ≤ 2 → n % 6 = 4 ∧ p + q = n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q + 6) ∧ (p + 2).primeFactorsList.length ≤ 2 ∧ (q + 6 + 2).primeFactorsList.length ≤ 2 ∧ p ≤ n ∧ q ≤ n) := by
  intro X n p q _ _ hmod hsum hp hp2 hq _ hq6 hq62
  refine ⟨hmod, hsum, hp, hq, hq6, hp2, hq62, by omega, by omega⟩
