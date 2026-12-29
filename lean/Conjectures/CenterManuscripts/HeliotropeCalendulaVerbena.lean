import Mathlib

theorem Conjectures.CenterManuscripts.HeliotropeCalendulaVerbena : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ l m x y : ℚ, l ≠ 0 → l ≠ 1 → m ≠ 0 → m ≠ 1 → (W (0, - (1 + l), 0, l, 0)).toAffine.Equation x y → ((W (0, - (1 + l), 0, l, 0)).toAffine.Equation 0 0 ∧ (W (0, - (1 + l), 0, l, 0)).toAffine.Equation 1 0 ∧ (W (0, - (1 + l), 0, l, 0)).toAffine.Equation l 0 ∧ (W (0, - (1 + l), 0, l, 0)).c₄ = 16 * (l ^ 2 - l + 1) ∧ (W (0, - (1 + l), 0, l, 0)).c₆ = 32 * (l + 1) * (2 * l - 1) * (l - 2) ∧ (W (0, - (1 + l), 0, l, 0)).Δ = 16 * l ^ 2 * (l - 1) ^ 2 ∧ (W (0, - (1 + l), 0, l, 0)).Δ ≠ 0 ∧ (y ^ 2 = x * (x - 1) * (x - l)) ∧ (y ^ 2 = - ((1 - x) * ((1 - x) - 1) * ((1 - x) - (1 - l)))) ∧ (W (0, - (1 + (1 - l)), 0, 1 - l, 0)).toAffine.Equation (1 - l) 0 ∧ (W (0, - (1 + (1 - l)), 0, 1 - l, 0)).c₄ = 16 * (l ^ 2 - l + 1) ∧ (W (0, - (1 + (1 - l)), 0, 1 - l, 0)).Δ = 16 * l ^ 2 * (l - 1) ^ 2 ∧ ((l ^ 2 - l + 1) ^ 3 * (m ^ 2 * (m - 1) ^ 2) - (m ^ 2 - m + 1) ^ 3 * (l ^ 2 * (l - 1) ^ 2) = (l - m) * (l * m - 1) * (l + m - 1) * (l * m - l + 1) * (l * m - l - m) * (l * m - m + 1)) ∧ (((m ^ 2 - m + 1) ^ 3 / (m ^ 2 * (m - 1) ^ 2) = (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)) ↔ (l - m) * (l * m - 1) * (l + m - 1) * (l * m - l + 1) * (l * m - l - m) * (l * m - m + 1) = 0) ∧ ((l - m) * (l * m - 1) * (l + m - 1) * (l * m - l + 1) * (l * m - l - m) * (l * m - m + 1) = 0 ↔ (l = m ∨ l * m = 1 ∨ l + m = 1 ∨ l * m - l + 1 = 0 ∨ l * m - l - m = 0 ∨ l * m - m + 1 = 0)))) := by
  intro W l m x y hl hl1 hm hm1 h
  have hl' : l - 1 ≠ 0 := sub_ne_zero.mpr hl1
  have hm' : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have hd : (W (0, -(1 + l), 0, l, 0)).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    <;> ring
  have hf : (l ^ 2 - l + 1) ^ 3 * (m ^ 2 * (m - 1) ^ 2) -
      (m ^ 2 - m + 1) ^ 3 * (l ^ 2 * (l - 1) ^ 2) =
      (l - m) * (l * m - 1) * (l + m - 1) * (l * m - l + 1) *
      (l * m - l - m) * (l * m - m + 1) := by ring
  simp [W, WeierstrassCurve.Affine.equation_iff] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, hd, ?_, ?_, ?_, ?_, ?_, ?_, hf, ?_, ?_⟩
  · simp [W, WeierstrassCurve.Affine.equation_iff]
  · simp [W, WeierstrassCurve.Affine.equation_iff] <;> ring
  · simp [W, WeierstrassCurve.Affine.equation_iff] <;> ring
  · simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring
  · simp [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  · rw [hd]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hl)) (pow_ne_zero _ hl')
  · linarith
  · linarith
  · simp [W, WeierstrassCurve.Affine.equation_iff] <;> ring
  · simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring
  · simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring
  · rw [← hf, div_eq_div_iff
      (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm'))
      (mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hl')), sub_eq_zero]
    exact eq_comm
  · simp only [mul_eq_zero, sub_eq_zero, or_assoc]
