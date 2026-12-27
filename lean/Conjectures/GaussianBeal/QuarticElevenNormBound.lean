import Mathlib

theorem Conjectures.GaussianBeal.QuarticElevenNormBound : (∀ T : ℕ, T ^ 11 < 2 ^ 194 → T ≤ 203739 ∧ ∀ u v : ℤ, u ^ 2 + v ^ 2 ≤ (T : ℤ) → |u| ≤ 451 ∧ |v| ≤ 451) := by
  intro T hT
  have hTle : T ≤ 203739 := by
    by_contra h
    push_neg at h
    have h1 : 203740 ^ 11 ≤ T ^ 11 := Nat.pow_le_pow_left h 11
    have h2 : 2 ^ 194 ≤ 203740 ^ 11 := by norm_num
    omega
  refine ⟨hTle, fun u v huv => ?_⟩
  constructor
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg v]
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]
