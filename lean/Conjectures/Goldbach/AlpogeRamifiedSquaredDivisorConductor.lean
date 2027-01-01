import Mathlib

theorem Conjectures.Goldbach.AlpogeRamifiedSquaredDivisorConductor : (∀ q d : ℕ,
  0 < q → 1 < d → d * d ∣ q →
  ¬ Squarefree q ∧ d ∣ q ∧ d < q ∧ 4 ≤ q) := by
  intro q d hq hd hsq
  have hdpos : 0 < d := by omega
  have hle : d * d ≤ q := Nat.le_of_dvd hq hsq
  have hlt : d < d * d := by
    simpa only [mul_one] using (Nat.mul_lt_mul_of_pos_left hd hdpos)
  have htwo : 2 ≤ d := by omega
  have hfour : 4 ≤ d * d := Nat.mul_le_mul htwo htwo
  refine ⟨?_, dvd_trans (dvd_mul_right d d) hsq, lt_of_lt_of_le hlt hle, le_trans hfour hle⟩
  intro hf
  have hu : IsUnit d := hf d hsq
  have hone : d ∣ (1 : ℕ) := isUnit_iff_dvd_one.mp hu
  have hbound : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hone
  omega
