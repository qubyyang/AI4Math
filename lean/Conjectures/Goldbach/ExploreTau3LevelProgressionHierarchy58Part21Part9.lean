import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExploreTau3LevelProgressionHierarchy58Part21Part9 : (letI := Classical.propDecidable;
∀ (X : ℝ), 2 ≤ X →
  (X ^ ((1 : ℝ) / 2) < X ^ ((58 : ℝ) / 115)) ∧
  (X ^ ((58 : ℝ) / 115) < X ^ ((21 : ℝ) / 41)) ∧
  (X ^ ((21 : ℝ) / 41) < X ^ ((9 : ℝ) / 17)) ∧
  (X ^ ((58 : ℝ) / 115) = (X ^ ((1 : ℝ) / 2)) * (X ^ ((1 : ℝ) / 230))) ∧
  (X ^ ((21 : ℝ) / 41) = (X ^ ((58 : ℝ) / 115)) * (X ^ ((37 : ℝ) / 4715))) ∧
  (X ^ ((9 : ℝ) / 17) = (X ^ ((21 : ℝ) / 41)) * (X ^ ((12 : ℝ) / 697)))) := by
  intro X hX
  have hX1 : (1 : ℝ) < X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num)
  · rw [← Real.rpow_add hX0]; congr 1; norm_num
  · rw [← Real.rpow_add hX0]; congr 1; norm_num
  · rw [← Real.rpow_add hX0]; congr 1; norm_num
