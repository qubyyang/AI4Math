import Mathlib

theorem Conjectures.CenterManuscripts.CedarQuillMeadow : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x1 y1 x2 y2 m : ℚ), (W a).toAffine.Equation x1 y1 → (W a).toAffine.Equation x2 y2 → x1 ≠ x2 → m * (x2 - x1) = y2 - y1 → (W a).toAffine.Equation (m ^ 2 + a.1 * m - a.2.1 - x1 - x2) (y1 + m * ((m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - x1)) ∧ (W a).toAffine.Equation (m ^ 2 + a.1 * m - a.2.1 - x1 - x2) (- (y1 + m * ((m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - x1)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - a.2.2.1) ∧ (- (y2 + m * ((m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - x2)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - a.2.2.1) = (- (y1 + m * ((m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - x1)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - a.2.2.1)) := by
  intro W a x1 y1 x2 y2 m h1 h2 hx hm
  have hy : y2 = y1 + m * (x2 - x1) := by linarith
  subst y2
  simp only [WeierstrassCurve.Affine.equation_iff, W] at h1 h2 ⊢
  let z := m ^ 2 + a.1 * m - a.2.1 - x1 - x2
  refine ⟨?_, ?_, by ring⟩
  all_goals
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx.symm)
    dsimp [z] at *
    linear_combination
      (x2 - (m ^ 2 + a.1 * m - a.2.1 - x1 - x2)) * h1 +
      ((m ^ 2 + a.1 * m - a.2.1 - x1 - x2) - x1) * h2
