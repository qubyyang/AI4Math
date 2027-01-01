import Mathlib

theorem Conjectures.RationalDistanceSquare.PrimePowerGap : (by
  classical
  exact ∀ p k r s : ℕ, Nat.Prime p → s ∣ (p ^ k) ^ 2 → r ∣ (p ^ k) ^ 2 →
    p ^ k < 3 * s → s < r → r < p ^ k → False) := by
  intro p k r s hp hs hr hbound hsr hrk
  rw [← pow_mul] at hs hr
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hs
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hr
  have hp2 : 2 ≤ p := hp.two_le
  have hp0 : 0 < p := by omega
  have hmono : Monotone (fun n : ℕ => p ^ n) := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
    have hpos : 0 < p ^ d := pow_pos hp0 _
    have hone : 1 ≤ p ^ d := by omega
    change p ^ a ≤ p ^ b
    rw [hd, pow_add]
    simpa using (Nat.mul_le_mul_left (p ^ a) hone)
  have hij : i < j := by
    by_contra h
    exact (not_le_of_gt hsr) (hmono (le_of_not_gt h))
  have hjk : j < k := by
    by_contra h
    exact (not_le_of_gt hrk) (hmono (le_of_not_gt h))
  have hik : i + 2 ≤ k := by omega
  have hsq : 3 ≤ p ^ 2 := by
    have hfour : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
    rw [pow_two]
    omega
  have hle : 3 * p ^ i ≤ p ^ k := calc
    3 * p ^ i = p ^ i * 3 := Nat.mul_comm _ _
    _ ≤ p ^ i * p ^ 2 := Nat.mul_le_mul_left _ hsq
    _ = p ^ (i + 2) := (pow_add p i 2).symm
    _ ≤ p ^ k := hmono hik
  exact (not_le_of_gt hbound) hle
