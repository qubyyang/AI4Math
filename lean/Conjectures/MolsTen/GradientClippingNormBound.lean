import Mathlib

theorem Conjectures.MolsTen.GradientClippingNormBound : (∀ (g c : ℝ), 0 < c → 0 < g → min g c ≤ c ∧ min g c ≤ g ∧ (g ≤ c → min g c = g) ∧ (c ≤ g → min g c = c) ∧ g * (c / g) = c ∧ 0 < min g c) := by
  intro g c hc hg
  refine ⟨min_le_right g c, min_le_left g c, fun h => min_eq_left h, fun h => min_eq_right h, ?_, lt_min hg hc⟩
  field_simp
