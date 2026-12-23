import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomAleOfEps : (by classical exact ∀ {α : Type*} {l : Filter α} {f g : α → ℝ}, (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ x in l, f x ≤ g x + ε + δ) → ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε) := by
  intro α l f g h ε hε
  filter_upwards [h (ε / 2) (half_pos hε) (ε / 2) (half_pos hε)] with x hx
  linarith
