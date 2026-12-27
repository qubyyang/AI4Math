import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.GeneralizedRamanujan.ExtremeWeight : (by
  classical
  exact ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E), ‖y‖ ≤ ‖x‖ → inner ℝ x y = ‖x‖^2 → y = x) := by
  intro E _ _ x y hle hinner
  have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hle 2
  have hdist : ‖x - y‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hinner]
    linarith
  have hzero : ‖x - y‖ ^ 2 = 0 := le_antisymm hdist (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
