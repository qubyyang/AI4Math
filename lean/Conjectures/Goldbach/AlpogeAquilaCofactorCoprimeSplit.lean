import Mathlib

theorem Conjectures.Goldbach.AlpogeAquilaCofactorCoprimeSplit : (∀ m h N : ℕ,
  Nat.Coprime m (h * N) → 1 ≤ m →
  Nat.Coprime m h ∧ Nat.Coprime m N ∧ 0 < m) := by
  intro m h N hc hm
  have split (a b : ℕ) (ha : a ∣ b) (hb : Nat.Coprime m b) : Nat.Coprime m a := by
    change Nat.gcd m a = 1
    exact Nat.dvd_one.mp (show Nat.gcd m a ∣ 1 from by
      change Nat.gcd m b = 1 at hb
      rw [← hb]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left m a) ((Nat.gcd_dvd_right m a).trans ha))
  exact ⟨split h (h * N) ⟨N, rfl⟩ hc,
    split N (h * N) ⟨h, Nat.mul_comm h N⟩ hc, by omega⟩
