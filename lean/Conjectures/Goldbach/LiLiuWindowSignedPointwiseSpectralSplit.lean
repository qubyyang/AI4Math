import Mathlib

theorem Conjectures.Goldbach.LiLiuWindowSignedPointwiseSpectralSplit : (∀ x t w : ℝ,
  0 ≤ t → 0 ≤ w →
  max x 0 - max (-x) 0 = x ∧
  max x 0 + max (-x) 0 = |x| ∧
  max (-x - t) 0 ≤ max (-x) 0 ∧
  max (-x) 0 ≤ max (-x - t) 0 + t ∧
  max (x - t) 0 ≤ max x 0 ∧
  max x 0 ≤ max (x - t) 0 + t ∧
  w * max (-x - t) 0 ≤ w * max (-x) 0 ∧
  w * (max x 0 - max (-x) 0) = w * x ∧
  w * max x 0 + w * max (-x) 0 = w * |x| ∧
  (max (-x - t) 0 = 0 ↔ -t ≤ x) ∧
  (max x 0 = 0 ↔ x ≤ 0)) := by
  intro x t w ht hw
  have shift (y : ℝ) :
      max (y - t) 0 ≤ max y 0 ∧ max y 0 ≤ max (y - t) 0 + t := by
    have hy : y ≤ max y 0 := le_max_left _ _
    have hzero : 0 ≤ max y 0 := le_max_right _ _
    have hyt : y - t ≤ max (y - t) 0 := le_max_left _ _
    have hzerot : 0 ≤ max (y - t) 0 := le_max_right _ _
    exact ⟨max_le (by linarith) hzero, max_le (by linarith) (by linarith)⟩
  have split : max x 0 - max (-x) 0 = x ∧ max x 0 + max (-x) 0 = |x| := by
    rcases le_total 0 x with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
  have zero_iff (y : ℝ) : max y 0 = 0 ↔ y ≤ 0 := by
    constructor
    · intro h
      calc
        y ≤ max y 0 := le_max_left _ _
        _ = 0 := h
    · exact max_eq_right
  refine ⟨split.1, split.2, (shift (-x)).1, (shift (-x)).2,
    (shift x).1, (shift x).2, mul_le_mul_of_nonneg_left (shift (-x)).1 hw,
    congrArg (fun a : ℝ => w * a) split.1, ?_, ?_, zero_iff x⟩
  · rw [← mul_add, split.2]
  · rw [zero_iff]
    constructor <;> intro h <;> linarith
