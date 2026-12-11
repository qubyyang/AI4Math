import Mathlib

theorem Conjectures.Goldbach.WangNonzeroSmoothCompactWindow : (by
  classical
  exact
    ∃ w : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
        Function.support w ⊆ Set.Icc (1/2 : ℝ) (5/2) ∧
        (∀ t : ℝ, 0 ≤ w t ∧ w t ≤ 1) ∧ w 1 = 1) := by
  classical
  let f : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, ?_, fun t => ⟨f.nonneg, f.le_one⟩, f.one_of_mem_closedBall (by simp [f])⟩
  intro t ht
  rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have hr : f.rOut = 1 / 2 := rfl
  rw [hr] at ht
  constructor <;> linarith
