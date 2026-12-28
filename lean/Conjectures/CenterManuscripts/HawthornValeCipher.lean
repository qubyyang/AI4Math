import Mathlib

theorem Conjectures.CenterManuscripts.HawthornValeCipher : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (s t : ℚ), (W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).b₂ = (W a).b₂ ∧ (W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).b₄ = (W a).b₄ ∧ (W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).b₆ = (W a).b₆ ∧ (W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).Δ = (W a).Δ ∧ (W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).c₄ = (W a).c₄ ∧ (W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).c₆ = (W a).c₆ ∧ ((W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).Δ ≠ 0 ↔ (W a).Δ ≠ 0) ∧ ∀ x y : ℚ, (W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)).toAffine.Equation x y ↔ (W a).toAffine.Equation x (y + s * x + t)) := by
  intro W a s t
  let V := W (a.1 + 2 * s, a.2.1 - s * a.1 - s ^ 2, a.2.2.1 + 2 * t, a.2.2.2.1 - s * a.2.2.1 - 2 * s * t - a.1 * t, a.2.2.2.2 - t ^ 2 - a.2.2.1 * t)
  have h₂ : V.b₂ = (W a).b₂ := by
    simp only [V, W, WeierstrassCurve.b₂]
    ring
  have h₄ : V.b₄ = (W a).b₄ := by
    simp only [V, W, WeierstrassCurve.b₄]
    ring
  have h₆ : V.b₆ = (W a).b₆ := by
    simp only [V, W, WeierstrassCurve.b₆]
    ring
  have h₈ : V.b₈ = (W a).b₈ := by
    simp only [V, W, WeierstrassCurve.b₈]
    ring
  have hd : V.Δ = (W a).Δ := by
    simp only [WeierstrassCurve.Δ, h₂, h₄, h₆, h₈]
  have hc₄ : V.c₄ = (W a).c₄ := by
    simp only [WeierstrassCurve.c₄, h₂, h₄]
  have hc₆ : V.c₆ = (W a).c₆ := by
    simp only [WeierstrassCurve.c₆, h₂, h₄, h₆]
  refine ⟨h₂, h₄, h₆, hd, hc₄, hc₆, ?_, ?_⟩
  · change V.Δ ≠ 0 ↔ (W a).Δ ≠ 0
    rw [hd]
  · intro x y
    rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
    simp only [W, WeierstrassCurve.toAffine]
    constructor <;> intro h <;> linear_combination h
