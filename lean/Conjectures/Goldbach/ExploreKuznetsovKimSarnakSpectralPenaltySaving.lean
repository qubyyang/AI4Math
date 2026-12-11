import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExploreKuznetsovKimSarnakSpectralPenaltySaving : (letI := Classical.propDecidable;
∀ (X θ : ℝ), 16 ≤ X → 0 ≤ θ → θ ≤ ((7 : ℝ) / 64) →
  (1 ≤ X ^ (2 * θ)) ∧
  (X ^ (2 * θ) ≤ X ^ ((7 : ℝ) / 32)) ∧
  (X ^ ((7 : ℝ) / 32) < X) ∧
  (X ^ ((7 : ℝ) / 32) = X * (X ^ (-((25 : ℝ) / 32))))) := by
  intro X θ hX hθ0 hθ1
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) < X := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.one_le_rpow hX1.le (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
  · simpa using Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num : ((7 : ℝ) / 32) < 1)
  · rw [show ((7 : ℝ) / 32) = 1 + -((25 : ℝ) / 32) by norm_num, Real.rpow_add hX0, Real.rpow_one]
