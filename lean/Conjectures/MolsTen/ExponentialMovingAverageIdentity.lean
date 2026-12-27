import Mathlib

theorem Conjectures.MolsTen.ExponentialMovingAverageIdentity : (∀ (a x y : ℝ), 0 ≤ a → a ≤ 1 → a + (1 - a) = 1 ∧ a * x + (1 - a) * x = x ∧ |(a * x + (1 - a) * y) - x| = (1 - a) * |y - x| ∧ (x ≤ y → x ≤ a * x + (1 - a) * y ∧ a * x + (1 - a) * y ≤ y)) := by
  intro a x y ha ha1
  have ha' : 0 ≤ 1 - a := by linarith
  refine ⟨by ring, by ring, ?_, ?_⟩
  · have h : a * x + (1 - a) * y - x = (1 - a) * (y - x) := by ring
    rw [h, abs_mul, abs_of_nonneg ha']
  · intro hxy
    have hsub : 0 ≤ y - x := by linarith
    have hp : 0 ≤ (1 - a) * (y - x) := mul_nonneg ha' hsub
    have hq : 0 ≤ a * (y - x) := mul_nonneg ha hsub
    have hcx : a * x + (1 - a) * y - x = (1 - a) * (y - x) := by ring
    have hcy : y - (a * x + (1 - a) * y) = a * (y - x) := by ring
    constructor <;> linarith [hp, hq, hcx, hcy]
