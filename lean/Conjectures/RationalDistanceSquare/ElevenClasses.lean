import Mathlib

theorem Conjectures.RationalDistanceSquare.ElevenClasses : (by
  classical
  exact ∀ x y : ZMod 11,
    (IsSquare (x ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + (y - 1) ^ 2) ∧
      IsSquare (x ^ 2 + (y - 1) ^ 2)) ↔
    ((x = 0 ∨ x = 1) ∧ y = 6) ∨ ((y = 0 ∨ y = 1) ∧ x = 6)) := by
  change ∀ x y : ZMod 11,
    ((∃ a : ZMod 11, x ^ 2 + y ^ 2 = a * a) ∧
      (∃ a : ZMod 11, (x - 1) ^ 2 + y ^ 2 = a * a) ∧
      (∃ a : ZMod 11, (x - 1) ^ 2 + (y - 1) ^ 2 = a * a) ∧
      (∃ a : ZMod 11, x ^ 2 + (y - 1) ^ 2 = a * a)) ↔
    ((x = 0 ∨ x = 1) ∧ y = 6) ∨ ((y = 0 ∨ y = 1) ∧ x = 6)
  decide
