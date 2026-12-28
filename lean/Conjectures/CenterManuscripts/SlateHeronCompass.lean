import Mathlib

theorem Conjectures.CenterManuscripts.SlateHeronCompass : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (u : ℚ), (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).Δ = u ^ 12 * (W a).Δ ∧ (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).c₄ = u ^ 4 * (W a).c₄ ∧ (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).c₆ = u ^ 6 * (W a).c₆ ∧ (u ≠ 0 → ((W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).Δ ≠ 0 ↔ (W a).Δ ≠ 0))) := by
  intro W a u
  have hΔ : (W (u * a.1, u ^ 2 * a.2.1, u ^ 3 * a.2.2.1, u ^ 4 * a.2.2.2.1, u ^ 6 * a.2.2.2.2)).Δ = u ^ 12 * (W a).Δ := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  refine ⟨hΔ, ?_, ?_, ?_⟩
  · simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  · simp only [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
    ring
  · intro hu
    rw [hΔ]
    simp [hu]
