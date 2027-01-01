import Mathlib

theorem Conjectures.Goldbach.LiLiuCoprimePrimeNondivisor : (∀ p N : ℕ,
  p.Prime → Nat.Coprime p N →
  ¬ p ∣ N ∧ 2 ≤ p ∧ p ≠ 1) := by
  intro p N hp hcop
  exact ⟨fun hd => (hp.dvd_iff_not_coprime.mp hd) hcop, hp.two_le, hp.ne_one⟩
