import Mathlib

theorem Conjectures.Goldbach.GouModFourSmallPrimeSquareMultipliersProductModFour : (∀ p k : ℕ,
  p.Prime → 3 < p → 10 ≤ k → k % 4 = 2 →
  Odd p ∧ (k * p) % 4 = 2 ∧ Even (k * p) ∧ ¬ 4 ∣ k * p) := by
  intro p k hp hp3 _ hk
  have hp2 : p % 2 = 1 := by
    have hn : ¬ 2 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    have hm : p % 2 ≠ 0 := by
      intro hz
      exact hn (Nat.dvd_iff_mod_eq_zero.mpr hz)
    omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hprod : (k * p) % 4 = 2 := by
    rw [Nat.mul_mod, hk]
    rcases hp4 with h | h <;> rw [h] <;> decide
  refine ⟨⟨p / 2, ?_⟩, hprod, ⟨k * p / 2, ?_⟩, ?_⟩
  · omega
  · omega
  · intro hd
    have hz := Nat.dvd_iff_mod_eq_zero.mp hd
    omega
