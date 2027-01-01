import Mathlib

theorem Conjectures.RationalDistanceSquare.FiveClasses : (by
  classical
  exact ∀ x y : ZMod 5,
    (IsSquare (x ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + (y - 1) ^ 2) ∧
      IsSquare (x ^ 2 + (y - 1) ^ 2)) ↔
    ((x = 0 ∨ x = 1) ∧ y = 3) ∨ ((y = 0 ∨ y = 1) ∧ x = 3)) := by
  change ∀ x y : ZMod 5,
    ((∃ a : ZMod 5, x ^ 2 + y ^ 2 = a * a) ∧
      (∃ a : ZMod 5, (x - 1) ^ 2 + y ^ 2 = a * a) ∧
      (∃ a : ZMod 5, (x - 1) ^ 2 + (y - 1) ^ 2 = a * a) ∧
      (∃ a : ZMod 5, x ^ 2 + (y - 1) ^ 2 = a * a)) ↔
    ((x = 0 ∨ x = 1) ∧ y = 3) ∨ ((y = 0 ∨ y = 1) ∧ x = 3)
  decide
