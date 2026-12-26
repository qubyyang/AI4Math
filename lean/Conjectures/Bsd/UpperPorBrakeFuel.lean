import Mathlib
import Conjectures.Bsd.ClosureUpperPorEchoV1

open Conjectures.Bsd.UpperPorEchoV1.Por

theorem Conjectures.Bsd.UpperPorBrakeFuel : (Conjectures.Bsd.UpperPorEchoV1.Por.PePorBrakeFuel) := by
  constructor
  · intro m₁ m₂ m₃ s₁ s₂ s₃ hm₁ _ _ _ _ _
    have bound (hs : s₁ ≤ 1) : m₁ * s₁ ≤ m₁ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hm₁.le
    refine ⟨bound, fun h => h, ?_, ?_⟩
    · intro h
      linarith only [h]
    · intro h hs hm
      have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hm
      have hle : m₂ * s₂ ≤ m₂ := h.trans ((bound hs).trans hm)
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using hle : m₂ * s₂ ≤ m₂ * 1) hm₂
  · intro x
    have factor : oathLower x = (2 - 4 * |x|) * x ^ 2 := by
      unfold oathLower
      rw [← sq_abs x]
      ring
    rw [factor]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hx h
      have hx₂ : 0 < x ^ 2 := by
        rw [← sq_abs x]
        exact sq_pos_of_pos hx
      exact mul_pos (by linarith only [h]) hx₂
    · intro h
      exact mul_nonneg (by linarith only [h]) (sq_nonneg x)
    · intro h
      exact mul_le_mul_of_nonneg_right (by linarith only [h]) (sq_nonneg x)
    · exact mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg x]) (sq_nonneg x)
