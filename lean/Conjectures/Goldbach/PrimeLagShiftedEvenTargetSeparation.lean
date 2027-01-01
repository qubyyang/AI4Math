import Mathlib

theorem Conjectures.Goldbach.PrimeLagShiftedEvenTargetSeparation : (∀ X H q n : ℕ,
  3 ≤ H → H ^ 5 ≤ X → X < (H + 1) ^ 5 →
  Nat.Prime q → H < q → q ≤ 2 * H →
  Even n → X ≤ n → n ≤ 2 * X →
  Odd q ∧ 3 ≤ q ∧ q % 2 = 1 ∧ 2 * H < 2 * q ∧ 2 * q ≤ 4 * H ∧
  X < q ^ 5 ∧ q ^ 5 ≤ 32 * X ∧
  2 * q < n ∧ Even (n - 2 * q) ∧ 0 < n - 2 * q ∧ n - 2 * q < n ∧
  (n - 2 * q) + 2 * q = n ∧ X - 4 * H ≤ n - 2 * q ∧
  n - 2 * q ≤ 2 * X ∧ (n - 2 * q) % 2 = 0 ∧
  (Nat.Coprime q (n - 2 * q) ∨ q ∣ n) ∧
  (¬ q ∣ n - 2 * q ∨ q ∣ n)) := by
  intro X H q n hH hHX hX hq hHq hqH hn hXn hnX
  have hq3 : 3 ≤ q := by omega
  have hqOdd : Odd q := by
    obtain ⟨k, hk⟩ := hq.even_sub_one (show q ≠ 2 by omega)
    exact ⟨k, by omega⟩
  have hqmod : q % 2 = 1 := by
    obtain ⟨k, hk⟩ := hqOdd
    omega
  have hlow : (H + 1) ^ 5 ≤ q ^ 5 := by
    exact pow_le_pow_left' (show H + 1 ≤ q by omega) 5
  have hupp : q ^ 5 ≤ 32 * X := by
    calc
      q ^ 5 ≤ (2 * H) ^ 5 := pow_le_pow_left' hqH 5
      _ = 32 * H ^ 5 := by ring
      _ ≤ 32 * X := Nat.mul_le_mul_left 32 hHX
  have hfour : 81 ≤ H ^ 4 := by
    simpa using (pow_le_pow_left' hH 4 : (3 : ℕ) ^ 4 ≤ H ^ 4)
  have hscale : 81 * H ≤ H ^ 5 := by
    simpa only [pow_succ (n := 4)] using Nat.mul_le_mul_right H hfour
  have hshift : 2 * q < n := by omega
  have hadd : n - 2 * q + 2 * q = n := by omega
  have hmod : (n - 2 * q) % 2 = 0 := by
    obtain ⟨k, hk⟩ := hn
    omega
  have heven : Even (n - 2 * q) := by
    exact ⟨(n - 2 * q) / 2, by omega⟩
  have hdvd : q ∣ n - 2 * q → q ∣ n := by
    intro hd
    have ht : q ∣ 2 * q := ⟨2, by omega⟩
    rw [← hadd]
    exact dvd_add hd ht
  refine ⟨hqOdd, hq3, hqmod, by omega, by omega, lt_of_lt_of_le hX hlow,
    hupp, hshift, heven, by omega, by omega, hadd, by omega, by omega, hmod, ?_, ?_⟩
  · rcases Nat.coprime_or_dvd_of_prime hq (n - 2 * q) with hc | hd
    · exact Or.inl hc
    · exact Or.inr (hdvd hd)
  · by_cases hd : q ∣ n - 2 * q
    · exact Or.inr (hdvd hd)
    · exact Or.inl hd
