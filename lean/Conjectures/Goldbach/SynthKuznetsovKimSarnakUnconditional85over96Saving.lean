import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.SynthKuznetsovKimSarnakUnconditional85over96Saving : (letI := Classical.propDecidable;
∀ (X θ : ℝ), 16 ≤ X → 0 ≤ θ → θ ≤ ((7 : ℝ) / 64) →
  ((X ^ ((2 : ℝ) / 3)) * (X ^ (2 * θ)) = X ^ (((2 : ℝ) / 3) + 2 * θ)) ∧
  (X ^ (((2 : ℝ) / 3) + 2 * θ) ≤ X ^ ((85 : ℝ) / 96)) ∧
  (X ^ ((85 : ℝ) / 96) < X) ∧
  (X ^ ((85 : ℝ) / 96) = X * (X ^ (-((11 : ℝ) / 96))))) := by
  intro X θ hX _hθ0 hθ1
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) < X := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.rpow_add hX0 _ _).symm
  · exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  · simpa using Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num : ((85 : ℝ) / 96) < 1)
  · rw [show ((85 : ℝ) / 96) = 1 + -((11 : ℝ) / 96) by norm_num, Real.rpow_add hX0, Real.rpow_one]
