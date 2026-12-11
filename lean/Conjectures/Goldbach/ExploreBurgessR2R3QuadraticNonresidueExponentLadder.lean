import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExploreBurgessR2R3QuadraticNonresidueExponentLadder : (letI := Classical.propDecidable;
∀ q : ℝ, 2 ≤ q → ((1 : ℝ) / 4 + 1 / (4 * 1) = 1 / 2 ∧ (1 : ℝ) / 4 + 1 / (4 * 2) = 3 / 8 ∧ (1 : ℝ) / 4 + 1 / (4 * 3) = 1 / 3 ∧ (1 : ℝ) / 4 + 1 / (4 * 4) = 5 / 16) ∧ ((1 : ℝ) / 4 < 5 / 16 ∧ (5 : ℝ) / 16 < 1 / 3 ∧ (1 : ℝ) / 3 < 3 / 8 ∧ (3 : ℝ) / 8 < 1 / 2) ∧ q ^ ((3 : ℝ) / 8) = q ^ ((1 : ℝ) / 2) * q ^ (-(1 : ℝ) / 8) ∧ q ^ ((1 : ℝ) / 3) = q ^ ((3 : ℝ) / 8) * q ^ (-(1 : ℝ) / 24) ∧ q ^ ((5 : ℝ) / 16) = q ^ ((1 : ℝ) / 3) * q ^ (-(1 : ℝ) / 48)) := by
  intro q hq
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hq0]; congr 1; norm_num
  · rw [← Real.rpow_add hq0]; congr 1; norm_num
  · rw [← Real.rpow_add hq0]; congr 1; norm_num
