import Mathlib

theorem Conjectures.Collatz.EscapeEntropyRoot : (by
  classical
  exact (∃! α : ℝ, 3 / 5 < α ∧ α < 5 / 8 ∧ Real.binEntropy α = α * Real.log 3)) := by
  let f : ℝ → ℝ := fun p => Real.binEntropy p - p * Real.log 3
  have hleft : 0 < f (3 / 5) := by
    have h := Real.log_lt_log (show (0 : ℝ) < 2 ^ 2 * 3 ^ 6 by norm_num)
      (show (2 : ℝ) ^ 2 * 3 ^ 6 < 5 ^ 5 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    norm_num at h
    dsimp only [f, Real.binEntropy]
    rw [show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num, Real.log_inv, Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hright : f (5 / 8) < 0 := by
    have h := Real.log_lt_log (show (0 : ℝ) < 8 ^ 8 by norm_num)
      (show (8 : ℝ) ^ 8 < 5 ^ 5 * 3 ^ 8 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    norm_num at h
    dsimp only [f, Real.binEntropy]
    rw [show (1 : ℝ) - 5 / 8 = 3 / 8 by norm_num, Real.log_inv, Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hc : Continuous f :=
    Real.binEntropy_continuous.sub (continuous_id.mul continuous_const)
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Ioo' (show (3 : ℝ) / 5 ≤ 5 / 8 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (5 / 8)) (f (3 / 5)) from ⟨hright, hleft⟩)
  have hanti : StrictAntiOn f (Set.Ioo (3 / 5) (5 / 8)) := by
    intro x hx y hy hxy
    have hsub : Set.Ioo ((3 : ℝ) / 5) (5 / 8) ⊆ Set.Icc 2⁻¹ 1 := by
      rintro p ⟨hp, hq⟩
      constructor <;> linarith
    exact sub_lt_sub (Real.binEntropy_strictAntiOn (hsub hx) (hsub hy) hxy)
      (mul_lt_mul_of_pos_right hxy (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
  refine ⟨a, ⟨ha.1, ha.2, sub_eq_zero.mp hfa⟩, ?_⟩
  rintro b ⟨hb₁, hb₂, hb⟩
  exact hanti.injOn ⟨hb₁, hb₂⟩ ha ((sub_eq_zero.mpr hb).trans hfa.symm)
