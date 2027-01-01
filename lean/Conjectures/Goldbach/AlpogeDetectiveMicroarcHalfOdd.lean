import Mathlib

theorem Conjectures.Goldbach.AlpogeDetectiveMicroarcHalfOdd : (∀ k : ℕ,
  10 ≤ k → k % 4 = 2 →
  Odd (k / 2) ∧ Even k ∧ ¬ 4 ∣ k) := by
  intro k _ hk
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨k / 4, ?_⟩
    omega
  · refine ⟨k / 2, ?_⟩
    omega
  · rintro ⟨m, hm⟩
    omega
