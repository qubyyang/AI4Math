import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.MolsTen.GradientDescentLemma : (∀ (f g : ℝ → ℝ) (L : ℝ), 0 < L → (∀ x y, f y ≤ f x + g x * (y - x) + L / 2 * (y - x) ^ 2) → ∀ x, f (x - g x / L) ≤ f x - (g x) ^ 2 / (2 * L)) := by
  intro f g L hL h x
  calc
    f (x - g x / L) ≤
        f x + g x * (x - g x / L - x) + L / 2 * (x - g x / L - x) ^ 2 :=
      h x (x - g x / L)
    _ = f x - (g x) ^ 2 / (2 * L) := by
      field_simp [ne_of_gt hL] <;> ring
