import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.MolsTen.DouglasRachfordResidualIdentity : (∀ (x a b : ℝ), x + ((2 * b - (2 * a - x)) - x) / 2 = x + (b - a) ∧ (x + ((2 * b - (2 * a - x)) - x) / 2) - x = b - a ∧ (x + (b - a)) + ((2 * b - (2 * a - (x + (b - a)))) - (x + (b - a))) / 2 = x + 2 * (b - a)) := by
  intro x a b
  constructor
  · ring
  constructor <;> ring
