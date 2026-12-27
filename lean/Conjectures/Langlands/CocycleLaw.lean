import Mathlib.Algebra.Group.Defs

-- The joint-spectrum manuscript's cocycle identity comes from expanding both
-- bracketings of the triple product and cancelling adjacent inverses.
-- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/03-joint-spectrum/paper.md
theorem Conjectures.Langlands.CocycleLaw : (by
  classical
  exact ∀ (G H : Type) [Group G] [Group H] (s : G → H), let c := fun x y => s x*s y*(s (x*y))⁻¹; ∀ x y z, c x y*c (x*y) z = s x*c y z*(s x)⁻¹*c x (y*z)) := by
  intro G H _ _ s
  dsimp only
  intro x y z
  simp only [mul_assoc, inv_mul_cancel_left]
