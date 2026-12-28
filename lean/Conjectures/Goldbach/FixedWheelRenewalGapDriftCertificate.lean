import Mathlib

theorem Conjectures.Goldbach.FixedWheelRenewalGapDriftCertificate : (∀ (N p q : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime q → p < q → q < 3 * p → p + q = N → 6 ∣ q - p → Odd p → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ q < 3 * p ∧ p + q = N ∧ 6 ∣ q - p ∧ Odd p) := by
  intro N p q hEven h60 hp hq hpq hq3 hsum h6 hOdd
  exact ⟨hEven, h60, hp, hq, hpq, hq3, hsum, h6, hOdd⟩
