import Mathlib

theorem Conjectures.CenterManuscripts.BrackenHeatherCombe : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (r s : ℚ), 4 * r ^ 3 + (W a).b₂ * r ^ 2 + 2 * (W a).b₄ * r + (W a).b₆ = 0 → 4 * s ^ 3 + (W a).b₂ * s ^ 2 + 2 * (W a).b₄ * s + (W a).b₆ = 0 → r ≠ s → (∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = 4 * (t - r) * (t - s) * (t - (- (W a).b₂ / 4 - r - s))) ∧ (4 * (- (W a).b₂ / 4 - r - s) ^ 3 + (W a).b₂ * (- (W a).b₂ / 4 - r - s) ^ 2 + 2 * (W a).b₄ * (- (W a).b₂ / 4 - r - s) + (W a).b₆ = 0) ∧ (12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 4 * (r - s) * (r - (- (W a).b₂ / 4 - r - s))) ∧ (12 * s ^ 2 + 2 * (W a).b₂ * s + 2 * (W a).b₄ = 4 * (s - r) * (s - (- (W a).b₂ / 4 - r - s))) ∧ (12 * (- (W a).b₂ / 4 - r - s) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 4 - r - s) + 2 * (W a).b₄ = 4 * ((- (W a).b₂ / 4 - r - s) - r) * ((- (W a).b₂ / 4 - r - s) - s)) ∧ ((12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄) * (12 * s ^ 2 + 2 * (W a).b₂ * s + 2 * (W a).b₄) * (12 * (- (W a).b₂ / 4 - r - s) ^ 2 + 2 * (W a).b₂ * (- (W a).b₂ / 4 - r - s) + 2 * (W a).b₄) = - 4 * (W a).Δ) ∧ ((W a).Δ = 16 * ((r - s) * (s - (- (W a).b₂ / 4 - r - s)) * ((- (W a).b₂ / 4 - r - s) - r)) ^ 2) ∧ (0 ≤ (W a).Δ) ∧ ((W a).Δ = 0 ↔ (- (W a).b₂ / 4 - r - s) = r ∨ (- (W a).b₂ / 4 - r - s) = s) ∧ (0 < (W a).Δ ↔ (- (W a).b₂ / 4 - r - s) ≠ r ∧ (- (W a).b₂ / 4 - r - s) ≠ s)) := by
  intro W a r s hr hs hrs
  let u := -(W a).b₂ / 4 - r - s
  have hu : (W a).b₂ = -4 * (r + s + u) := by
    unfold u
    ring
  have h4 : (W a).b₄ = 2 * (r * s + r * u + s * u) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
    linear_combination hr / 2 - hs / 2 - (r ^ 2 - s ^ 2) / 2 * hu
  have h6 : (W a).b₆ = -4 * r * s * u := by
    linear_combination hr - r ^ 2 * hu - 2 * r * h4
  have h8 : (W a).b₈ = ((W a).b₂ * (W a).b₆ - (W a).b₄ ^ 2) / 4 := by
    unfold WeierstrassCurve.b₈ WeierstrassCurve.b₂ WeierstrassCurve.b₆ WeierstrassCurve.b₄
    ring
  have hd : (W a).Δ = 16 * ((r - s) * (s - u) * (u - r)) ^ 2 := by
    unfold WeierstrassCurve.Δ
    rw [h8, hu, h4, h6]
    ring
  have hn : 0 ≤ (W a).Δ := by
    rw [hd]
    positivity
  have hz : (W a).Δ = 0 ↔ u = r ∨ u = s := by
    rw [hd]
    simp [sub_eq_zero, hrs, eq_comm (a := s) (b := u), or_comm]
  have hp : 0 < (W a).Δ ↔ u ≠ r ∧ u ≠ s := by
    rw [lt_iff_le_and_ne, and_iff_right hn, ne_comm, Ne, hz, not_or]
  change (∀ t : ℚ, 4 * t ^ 3 + (W a).b₂ * t ^ 2 + 2 * (W a).b₄ * t + (W a).b₆ = 4 * (t - r) * (t - s) * (t - u)) ∧
    (4 * u ^ 3 + (W a).b₂ * u ^ 2 + 2 * (W a).b₄ * u + (W a).b₆ = 0) ∧
    (12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄ = 4 * (r - s) * (r - u)) ∧
    (12 * s ^ 2 + 2 * (W a).b₂ * s + 2 * (W a).b₄ = 4 * (s - r) * (s - u)) ∧
    (12 * u ^ 2 + 2 * (W a).b₂ * u + 2 * (W a).b₄ = 4 * (u - r) * (u - s)) ∧
    ((12 * r ^ 2 + 2 * (W a).b₂ * r + 2 * (W a).b₄) * (12 * s ^ 2 + 2 * (W a).b₂ * s + 2 * (W a).b₄) * (12 * u ^ 2 + 2 * (W a).b₂ * u + 2 * (W a).b₄) = -4 * (W a).Δ) ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hd, hn, hz, hp⟩
  · intro t
    rw [hu, h4, h6]
    ring
  · rw [hu, h4, h6]
    ring
  · rw [hu, h4]
    ring
  · rw [hu, h4]
    ring
  · rw [hu, h4]
    ring
  · rw [hu, h4, hd]
    ring
