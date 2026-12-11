import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthMotohashiBtToGoldbachChenP2UpperCeiling : (letI := Classical.propDecidable;
∀ (θ M S : ℝ), 0 < θ → θ < 1 → 0 < M → let U_mv := (2 / (1 - θ)) * M; let U_mot := (16 / (8 - 3 * θ)) * M; (S - (1 / 2) * U_mot) - (S - (1 / 2) * U_mv) = 5 * θ * M / ((1 - θ) * (8 - 3 * θ)) ∧ S - (1 / 2) * U_mv < S - (1 / 2) * U_mot) := by
  intro θ M S hθ0 hθ1 hM
  dsimp only
  have h1 : (0 : ℝ) < 1 - θ := by linarith
  have h2 : (0 : ℝ) < 8 - 3 * θ := by linarith
  have heq : (S - (1 / 2) * ((16 / (8 - 3 * θ)) * M)) - (S - (1 / 2) * ((2 / (1 - θ)) * M)) =
      5 * θ * M / ((1 - θ) * (8 - 3 * θ)) := by
    field_simp [h1.ne', h2.ne']
    ring
  have hpos : 0 < 5 * θ * M / ((1 - θ) * (8 - 3 * θ)) := div_pos (by nlinarith) (mul_pos h1 h2)
  exact ⟨heq, by linarith⟩
