import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExploreTwf5over8SieveMarginToChenLift : (letI := Classical.propDecidable;
∀ α : ℝ, 0 < α → α < 1 / 4 → (Real.log (((5 : ℝ) / 8) / α - 1) - Real.log (((1 : ℝ) / 2) / α - 1) = Real.log (1 + 1 / (4 * (1 - 2 * α)))) ∧ 0 < Real.log (1 + 1 / (4 * (1 - 2 * α))) ∧ (α = 1 / 6 → Real.log (1 + 1 / (4 * (1 - 2 * α))) = Real.log (11 / 8))) := by
  intro α hα hα4
  have h1 : 0 < ((5 : ℝ) / 8) / α - 1 := by
    have : 1 < ((5 : ℝ) / 8) / α := (one_lt_div hα).mpr (by linarith)
    linarith
  have h2 : 0 < ((1 : ℝ) / 2) / α - 1 := by
    have : 1 < ((1 : ℝ) / 2) / α := (one_lt_div hα).mpr (by linarith)
    linarith
  have hden : 0 < 4 * (1 - 2 * α) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.log_div h1.ne' h2.ne']
    congr 1
    have hα0 : α ≠ 0 := hα.ne'
    have hden0 : 4 * (1 - 2 * α) ≠ 0 := hden.ne'
    have h12 : 1 - 2 * α ≠ 0 := by linarith
    have hlhs : (((5 : ℝ) / 8) / α - 1) / (((1 : ℝ) / 2) / α - 1) =
        (5 - 8 * α) / (4 * (1 - 2 * α)) := by
      rw [div_eq_div_iff h2.ne' hden0]
      field_simp [hα0]
      ring
    have hrhs : (1 : ℝ) + 1 / (4 * (1 - 2 * α)) = (5 - 8 * α) / (4 * (1 - 2 * α)) := by
      rw [one_add_div hden0]
      congr 1
      ring
    rw [hlhs, hrhs]
  · apply Real.log_pos
    have hpos : 0 < 1 / (4 * (1 - 2 * α)) := div_pos one_pos hden
    linarith
  · intro h6
    rw [h6]
    norm_num
