import Mathlib

theorem Conjectures.CenterManuscripts.LarkspurMarjoramSpeedwell : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (X Y Z : ℚ), (∀ u : ℚ, ((u * Y) ^ 2 * (u * Z) + a.1 * (u * X) * (u * Y) * (u * Z) + a.2.2.1 * (u * Y) * (u * Z) ^ 2 - (u * X) ^ 3 - a.2.1 * (u * X) ^ 2 * (u * Z) - a.2.2.2.1 * (u * X) * (u * Z) ^ 2 - a.2.2.2.2 * (u * Z) ^ 3) = u ^ 3 * (Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3)) ∧ (Z ≠ 0 → Z ^ 3 * ((Y / Z) ^ 2 + a.1 * (X / Z) * (Y / Z) + a.2.2.1 * (Y / Z) - (X / Z) ^ 3 - a.2.1 * (X / Z) ^ 2 - a.2.2.2.1 * (X / Z) - a.2.2.2.2) = (Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3) ∧ ((Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3) = 0 ↔ (W a).toAffine.Equation (X / Z) (Y / Z))) ∧ ((Y ^ 2 * 0 + a.1 * X * Y * 0 + a.2.2.1 * Y * 0 ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * 0 - a.2.2.2.1 * X * 0 ^ 2 - a.2.2.2.2 * 0 ^ 3) = - X ^ 3 ∧ ((Y ^ 2 * 0 + a.1 * X * Y * 0 + a.2.2.1 * Y * 0 ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * 0 - a.2.2.2.1 * X * 0 ^ 2 - a.2.2.2.2 * 0 ^ 3) = 0 ↔ X = 0)) ∧ ((Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3) = 0 → (X = 0 ∧ Y = 0 ∧ Z = 0) ∨ (Z ≠ 0 ∧ (W a).toAffine.Equation (X / Z) (Y / Z)) ∨ (X = 0 ∧ Z = 0 ∧ Y ≠ 0)) ∧ (∀ x y : ℚ, (W a).toAffine.Equation x y ↔ (y ^ 2 * 1 + a.1 * x * y * 1 + a.2.2.1 * y * 1 ^ 2 - x ^ 3 - a.2.1 * x ^ 2 * 1 - a.2.2.2.1 * x * 1 ^ 2 - a.2.2.2.2 * 1 ^ 3) = 0 ∧ ∀ u : ℚ, u ≠ 0 → ((u * y) ^ 2 * u + a.1 * (u * x) * (u * y) * u + a.2.2.1 * (u * y) * u ^ 2 - (u * x) ^ 3 - a.2.1 * (u * x) ^ 2 * u - a.2.2.2.1 * (u * x) * u ^ 2 - a.2.2.2.2 * u ^ 3) = 0) ∧ (X * (a.1 * Y * Z - 3 * X ^ 2 - 2 * a.2.1 * X * Z - a.2.2.2.1 * Z ^ 2) + Y * (2 * Y * Z + a.1 * X * Z + a.2.2.1 * Z ^ 2) + Z * (Y ^ 2 + a.1 * X * Y + 2 * a.2.2.1 * Y * Z - a.2.1 * X ^ 2 - 2 * a.2.2.2.1 * X * Z - 3 * a.2.2.2.2 * Z ^ 2) = 3 * (Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3) ∧ (1 ^ 2 * 0 + a.1 * 0 * 1 * 0 + a.2.2.1 * 1 * 0 ^ 2 - 0 ^ 3 - a.2.1 * 0 ^ 2 * 0 - a.2.2.2.1 * 0 * 0 ^ 2 - a.2.2.2.2 * 0 ^ 3) = 0 ∧ (a.1 * 1 * 0 - 3 * (0 : ℚ) ^ 2 - 2 * a.2.1 * 0 * 0 - a.2.2.2.1 * (0 : ℚ) ^ 2) = 0 ∧ (2 * 1 * 0 + a.1 * 0 * 0 + a.2.2.1 * (0 : ℚ) ^ 2) = 0 ∧ (1 ^ 2 + a.1 * 0 * 1 + 2 * a.2.2.1 * 1 * 0 - a.2.1 * (0 : ℚ) ^ 2 - 2 * a.2.2.2.1 * 0 * 0 - 3 * a.2.2.2.2 * (0 : ℚ) ^ 2) = 1) ∧ (∀ X' Y' Z' : ℚ, (Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 - a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3) = 0 → Z = 0 → Y ≠ 0 → (Y' ^ 2 * Z' + a.1 * X' * Y' * Z' + a.2.2.1 * Y' * Z' ^ 2 - X' ^ 3 - a.2.1 * X' ^ 2 * Z' - a.2.2.2.1 * X' * Z' ^ 2 - a.2.2.2.2 * Z' ^ 3) = 0 → Z' = 0 → Y' ≠ 0 → ∃ u : ℚ, u ≠ 0 ∧ X' = u * X ∧ Y' = u * Y ∧ Z' = u * Z)) := by
  intro W a X Y Z
  have he (x y : ℚ) : (W a).toAffine.Equation x y ↔
      y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 -
        a.2.2.2.1 * x - a.2.2.2.2 = 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [W]
    constructor <;> intro h <;> linarith
  have hd (hz : Z ≠ 0) :
      Z ^ 3 * ((Y / Z) ^ 2 + a.1 * (X / Z) * (Y / Z) + a.2.2.1 * (Y / Z) -
        (X / Z) ^ 3 - a.2.1 * (X / Z) ^ 2 - a.2.2.2.1 * (X / Z) - a.2.2.2.2) =
      Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 -
        a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3 := by
    field_simp
    <;> ring
  have hi (hz : Z ≠ 0) :
      (Y ^ 2 * Z + a.1 * X * Y * Z + a.2.2.1 * Y * Z ^ 2 - X ^ 3 -
        a.2.1 * X ^ 2 * Z - a.2.2.2.1 * X * Z ^ 2 - a.2.2.2.2 * Z ^ 3 = 0 ↔
        (W a).toAffine.Equation (X / Z) (Y / Z)) := by
    rw [← hd hz, he, mul_eq_zero]
    simp [hz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    ring
  · intro hz
    exact ⟨hd hz, hi hz⟩
  · simp
  · intro h
    by_cases hz : Z = 0
    · subst Z
      simp at h
      by_cases hy : Y = 0
      · exact Or.inl ⟨h, hy, rfl⟩
      · exact Or.inr (Or.inr ⟨h, rfl, hy⟩)
    · exact Or.inr (Or.inl ⟨hz, (hi hz).mp h⟩)
  · intro x y
    rw [he]
    constructor
    · intro h
      constructor
      · simpa using h
      · intro u _
        linear_combination u ^ 3 * h
    · rintro ⟨h, _⟩
      simpa using h
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro X' Y' Z' h hz hy h' hz' hy'
    subst Z
    subst Z'
    simp at h h'
    subst X
    subst X'
    exact ⟨Y' / Y, div_ne_zero hy' hy, by simp, (div_mul_cancel₀ Y' hy).symm, by simp⟩
