import Mathlib

theorem Conjectures.Goldbach.AlpogePrimeConductorSquarefreeDivisor : (∀ q : ℕ,
  Nat.Prime q →
  Squarefree q ∧ 2 ≤ q ∧ ∀ d : ℕ, d ∣ q → d = 1 ∨ d = q) := by
  intro q hq
  have hd : ∀ d : ℕ, d ∣ q → d = 1 ∨ d = q := by
    intro d h
    by_cases h1 : d = 1
    · exact Or.inl h1
    · exact Or.inr ((hq.dvd_iff_eq h1).mp h).symm
  refine ⟨?_, hq.two_le, hd⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp h
  have hpq : p ∣ q := dvd_trans (dvd_mul_right p p) h
  have he : p = q := (hd p hpq).resolve_left hp.ne_one
  have hle : p * p ≤ q := Nat.le_of_dvd hq.pos h
  have hlt : p * 1 < p * p :=
    Nat.mul_lt_mul_of_pos_left (by have := hp.two_le; omega) hp.pos
  rw [Nat.mul_one] at hlt
  omega
