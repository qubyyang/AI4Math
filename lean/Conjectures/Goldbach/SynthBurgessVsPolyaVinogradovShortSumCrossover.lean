import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthBurgessVsPolyaVinogradovShortSumCrossover : (letI := Classical.propDecidable;
∀ (r : ℕ) (α : ℝ), 2 ≤ r → let B := α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2); (B < α ↔ 1 / 4 + 1 / (4 * (r : ℝ)) < α) ∧ (B < 1 / 2 ↔ α < 1 / 2 + 1 / (4 * (r : ℝ))) ∧ (1 / 2 + 1 / (4 * (r : ℝ))) - (1 / 4 + 1 / (4 * (r : ℝ))) = 1 / 4) := by
  intro r α hr
  dsimp only
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hdiff1 : α - (α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) =
      (α - (1 / 4 + 1 / (4 * (r : ℝ)))) / (r : ℝ) := by
    field_simp [hr0.ne']; ring
  have hdiff2 : (1 : ℝ) / 2 - (α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) =
      ((1 / 2 + 1 / (4 * (r : ℝ))) - α) * ((r : ℝ) - 1) / (r : ℝ) := by
    field_simp [hr0.ne']; ring
  refine ⟨?_, ?_, by ring⟩
  · constructor <;> intro h
    · have hpos : 0 < (α - (1 / 4 + 1 / (4 * (r : ℝ)))) / (r : ℝ) := by linarith
      have := (div_pos_iff_of_pos_right hr0).mp hpos
      linarith
    · have hpos : 0 < (α - (1 / 4 + 1 / (4 * (r : ℝ)))) / (r : ℝ) := div_pos (by linarith) hr0
      linarith
  · constructor <;> intro h
    · have hpos : 0 < ((1 / 2 + 1 / (4 * (r : ℝ))) - α) * ((r : ℝ) - 1) / (r : ℝ) := by linarith
      have hm : 0 < ((1 / 2 + 1 / (4 * (r : ℝ))) - α) * ((r : ℝ) - 1) :=
        (div_pos_iff_of_pos_right hr0).mp hpos
      have := (mul_pos_iff_of_pos_right hr1).mp hm
      linarith
    · have hpos : 0 < ((1 / 2 + 1 / (4 * (r : ℝ))) - α) * ((r : ℝ) - 1) / (r : ℝ) :=
        div_pos (mul_pos (by linarith) hr1) hr0
      linarith
