import Mathlib

theorem Conjectures.Goldbach.Red2SemiprimeDiagonalDivisor : (∀ N p q r : ℕ,
  Nat.Prime q → Nat.Prime r → q ≤ r → N - p = q * r →
  q * q ≤ N - p ∧ q ∣ N - p ∧ r ∣ N - p ∧ q < N - p) := by
  intro N p q r hq hr hqr he
  rw [he]
  refine ⟨Nat.mul_le_mul_left q hqr, ⟨r, rfl⟩, ⟨q, Nat.mul_comm q r⟩, ?_⟩
  have h : q * 2 ≤ q * r := Nat.mul_le_mul_left q hr.two_le
  have hq2 := hq.two_le
  rw [Nat.mul_succ, Nat.mul_one] at h
  omega
