import Mathlib

theorem Conjectures.MolsTen.SpectralNormalizationScalingBound : (∀ (w sigma : ℝ), 0 < sigma → w / sigma * sigma = w ∧ (|w| ≤ sigma → |w / sigma| ≤ 1) ∧ (0 ≤ w → w ≤ sigma → w / sigma ≤ 1) ∧ sigma / sigma = 1) := by
  intro w sigma hsigma
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_mul_cancel₀ w (ne_of_gt hsigma)
  · intro h
    rw [abs_div, abs_of_pos hsigma]
    simpa [div_self (ne_of_gt hsigma)] using div_le_div_of_nonneg_right h (le_of_lt hsigma)
  · intro h0 hle
    simpa [div_self (ne_of_gt hsigma)] using div_le_div_of_nonneg_right hle (le_of_lt hsigma)
  · exact div_self (ne_of_gt hsigma)
