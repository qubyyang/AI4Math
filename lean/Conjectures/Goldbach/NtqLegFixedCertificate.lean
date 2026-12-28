import Mathlib

theorem Conjectures.Goldbach.NtqLegFixedCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 6 → 150 ≤ p → q ≤ 157 → Odd q → p % 9 = 7 → q % 8 = 5 → p + q = 308 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 6 ∧ 150 ≤ p ∧ q ≤ 157 ∧ Odd q ∧ p % 9 = 7 ∧ q % 8 = 5 ∧ p + q = 308) := by
  intro p q hp hq heq hlo hhi hodd hmodp hmodq hsum
  exact ⟨hp, hq, heq, hlo, hhi, hodd, hmodp, hmodq, hsum⟩
