import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.LonelyRunner.NineRunnerBoundedRatioCase : (∀ v : Fin 9 → ℝ, ∀ i : Fin 9, ∀ m : ℝ, 0 < m → (∀ j : Fin 9, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 8 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 9, j ≠ i → 1 / (9 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm hbound
  have h9m : 0 < (9 : ℝ) * m := by linarith
  have h9_ne : (9 : ℝ) ≠ 0 := by linarith
  have h19 : (1 / (9 : ℝ)) * (9 * m) = m := by
    rw [← mul_assoc, one_div_mul_cancel h9_ne, one_mul]
  have h89 : (8 / (9 : ℝ)) * (9 * m) = 8 * m := by
    rw [← mul_assoc, div_mul_cancel₀ 8 h9_ne]
  refine ⟨1 / (9 * m), div_pos one_pos h9m, fun j hj => ?_⟩
  obtain ⟨hlow, hhigh⟩ := hbound j hj
  set x : ℝ := (v j - v i) * (1 / (9 * m))
  have hx_mul : x * (9 * m) = v j - v i := by
    dsimp [x]
    rw [mul_assoc, one_div_mul_cancel (ne_of_gt h9m), mul_one]
  rcases le_total 0 (v j - v i) with hpos | hneg
  · have h1 : (1 / (9 : ℝ)) * (9 * m) ≤ x * (9 * m) := by
      rw [h19, hx_mul, ← abs_of_nonneg hpos]
      exact hlow
    have h2 : x * (9 * m) ≤ (8 / (9 : ℝ)) * (9 * m) := by
      rw [h89, hx_mul, ← abs_of_nonneg hpos]
      exact hhigh
    have hx_ge : 1 / (9 : ℝ) ≤ x := le_of_mul_le_mul_right h1 h9m
    have hx_le : x ≤ 8 / (9 : ℝ) := le_of_mul_le_mul_right h2 h9m
    have hfract : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfract]
    exact le_min hx_ge (by linarith)
  · have h1 : (1 / (9 : ℝ)) * (9 * m) ≤ (-x) * (9 * m) := by
      rw [h19, neg_mul, hx_mul, ← abs_of_nonpos hneg]
      exact hlow
    have h2 : (-x) * (9 * m) ≤ (8 / (9 : ℝ)) * (9 * m) := by
      rw [h89, neg_mul, hx_mul, ← abs_of_nonpos hneg]
      exact hhigh
    have hnx_ge : 1 / (9 : ℝ) ≤ -x := le_of_mul_le_mul_right h1 h9m
    have hnx_le : -x ≤ 8 / (9 : ℝ) := le_of_mul_le_mul_right h2 h9m
    have hfract : Int.fract x = x + 1 := by
      rw [← Int.fract_add_one x]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfract]
    exact le_min (by linarith) (by linarith)
