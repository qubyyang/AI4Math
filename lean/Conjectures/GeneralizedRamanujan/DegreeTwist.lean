import Mathlib.Analysis.Complex.Basic

theorem Conjectures.GeneralizedRamanujan.DegreeTwist : (by
  classical
  exact ∀ (z w : ℂ) (d : ℕ), 0 < d → ‖w‖ = 1 → ‖z ^ d * w‖ = 1 → ‖z‖ = 1 ∧ ∀ n : ℤ, ‖z ^ n * w‖ = 1) := by
  intro z w d hd hw hzw
  have hpow : ‖z‖ ^ d = 1 := by
    simpa only [norm_mul, norm_pow, hw, mul_one] using hzw
  have hz : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.ne_of_gt hd)).mp hpow
  refine ⟨hz, ?_⟩
  intro n
  rw [norm_mul, norm_zpow, hz, hw, one_zpow, mul_one]
