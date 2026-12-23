import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedEcTowerB : (by classical exact ∀ (K : Subring (Quaternion ℝ)) (q : ℚ), ∃ n : ℕ, n ≠ 0 ∧ n • ((q : ℚ) : Quaternion ℝ) ∈ K) := by
  intro K q
  refine ⟨q.den, q.den_ne_zero, ?_⟩
  have h : q.den • ((q : ℚ) : Quaternion ℝ) = (q.num : Quaternion ℝ) := by
    have hq : ((q.den : ℝ) * (q : ℝ)) = (q.num : ℝ) := by
      have : ((q.den : ℚ) * q) = (q.num : ℚ) := by
        rw [mul_comm]
        exact_mod_cast Rat.mul_den_eq_num q
      exact_mod_cast this
    ext <;> simp [nsmul_eq_mul, hq]
  rw [h]
  exact intCast_mem K q.num
