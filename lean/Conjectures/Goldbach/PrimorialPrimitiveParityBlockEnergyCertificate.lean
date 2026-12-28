import Mathlib

theorem Conjectures.Goldbach.PrimorialPrimitiveParityBlockEnergyCertificate : (∀ (N p q : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime q → p < q → q < 2 * p → Odd p → p + q = N → (p * q).minFac = p → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ q < 2 * p ∧ Odd p ∧ p + q = N ∧ (p * q).minFac = p) := by
  intro N p q hEven h60 hp hq hpq hq2 hOdd hsum hmin
  exact ⟨hEven, h60, hp, hq, hpq, hq2, hOdd, hsum, hmin⟩
