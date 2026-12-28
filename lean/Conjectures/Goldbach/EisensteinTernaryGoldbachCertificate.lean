import Mathlib

theorem Conjectures.Goldbach.EisensteinTernaryGoldbachCertificate : (∀ (N p q r : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r → p < q → q < r → p + q + r = N → Odd N → r < 2 * q → 30 ≤ N → Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p < q ∧ q < r ∧ p + q + r = N ∧ Odd N ∧ r < 2 * q ∧ 30 ≤ N) := by
  intro N p q r hp hq hr hpq hqr hsum hodd hrq h30
  exact ⟨hp, hq, hr, hpq, hqr, hsum, hodd, hrq, h30⟩
