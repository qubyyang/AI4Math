import Mathlib.Data.ZMod.Defs

theorem Conjectures.Goldbach.SquaresModEightValues : (by
  classical
  exact ∀ x : ZMod 8, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4) := by
  decide
