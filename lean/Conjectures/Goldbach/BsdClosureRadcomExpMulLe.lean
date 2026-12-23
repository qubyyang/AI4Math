import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomExpMulLe : (by classical exact ∀ (M : ℝ) {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ ⦃s t a : ℝ⦄, s ≤ t + δ → 0 ≤ a → a ≤ M → Real.exp s * a ≤ Real.exp t * (a + ε)) := by
  intro M ε hε
  by_cases hM : 0 < M
  · have hpos : 0 < 1 + ε / M := by positivity
    refine ⟨Real.log (1 + ε / M), Real.log_pos (lt_add_of_pos_right 1 (div_pos hε hM)), ?_⟩
    intro s t a hst ha0 haM
    have h1 : Real.exp s ≤ Real.exp (t + Real.log (1 + ε / M)) := Real.exp_le_exp.mpr hst
    have h2 : Real.exp s * a ≤ Real.exp t * (1 + ε / M) * a := by
      rw [Real.exp_add, Real.exp_log hpos] at h1
      exact mul_le_mul_of_nonneg_right h1 ha0
    have h3 : (1 + ε / M) * a ≤ a + ε := by
      have hdiv : ε / M * a ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM]
        nlinarith
      linarith
    have h4 : Real.exp t * ((1 + ε / M) * a) ≤ Real.exp t * (a + ε) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg t)
    linarith
  · refine ⟨1, one_pos, ?_⟩
    intro s t a _ ha0 haM
    have ha : a = 0 := le_antisymm (le_trans haM (not_lt.mp hM)) ha0
    subst ha
    simp only [mul_zero, zero_add]
    exact mul_nonneg (Real.exp_nonneg t) hε.le
