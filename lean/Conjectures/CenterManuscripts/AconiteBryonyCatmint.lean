import Mathlib

theorem Conjectures.CenterManuscripts.AconiteBryonyCatmint : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b x y U V P Q : ℚ, b ≠ 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → x ≠ 0 → y ≠ 0 → y ^ 2 = x ^ 6 + a * x ^ 2 + b → (W (0, 0, 0, a, b)).toAffine.Equation U V → U ≠ 0 → V ≠ 0 → (W (0, a, 0, 0, b ^ 2)).toAffine.Equation P Q → P ≠ 0 → Q ≠ 0 → ((W (0, 0, 0, a, b)).toAffine.Equation (x ^ 2) y ∧ (W (0, 0, 0, a, b)).toAffine.Equation (x ^ 2) (- y) ∧ (W (0, a, 0, 0, b ^ 2)).toAffine.Equation (b / x ^ 2) (b * y / x ^ 3) ∧ (W (0, a, 0, 0, b ^ 2)).toAffine.Equation (b / x ^ 2) (- (b * y / x ^ 3)) ∧ b / x ^ 2 ≠ 0 ∧ b * y / x ^ 3 ≠ 0 ∧ x ^ 2 * (b / x ^ 2) = b ∧ b / (b / x ^ 2) = x ^ 2 ∧ (b * y / x ^ 3) * x ^ 3 / b = y ∧ (b * y / x ^ 3) ^ 2 = (b / x ^ 2) ^ 3 + a * (b / x ^ 2) ^ 2 + b ^ 2 ∧ V ^ 2 = U ^ 3 + a * U + b ∧ (b * V) ^ 2 / U ^ 3 = (b / U) ^ 3 + a * (b / U) ^ 2 + b ^ 2 ∧ Q ^ 2 = P ^ 3 + a * P ^ 2 + b ^ 2 ∧ b * Q ^ 2 / P ^ 3 = (b / P) ^ 3 + a * (b / P) + b ∧ (W (0, a, 0, 0, b ^ 2)).toAffine.Equation 0 b ∧ (W (0, a, 0, 0, b ^ 2)).toAffine.Equation 0 (- b) ∧ (W (0, 0, 0, a, b)).b₂ = 0 ∧ (W (0, 0, 0, a, b)).b₄ = 2 * a ∧ (W (0, 0, 0, a, b)).b₆ = 4 * b ∧ (W (0, 0, 0, a, b)).b₈ = - a ^ 2 ∧ (W (0, 0, 0, a, b)).c₄ = - 48 * a ∧ (W (0, 0, 0, a, b)).c₆ = - 864 * b ∧ (W (0, 0, 0, a, b)).Δ = - 16 * (4 * a ^ 3 + 27 * b ^ 2) ∧ (W (0, 0, 0, a, b)).Δ ≠ 0 ∧ (W (0, a, 0, 0, b ^ 2)).b₂ = 4 * a ∧ (W (0, a, 0, 0, b ^ 2)).b₄ = 0 ∧ (W (0, a, 0, 0, b ^ 2)).b₆ = 4 * b ^ 2 ∧ (W (0, a, 0, 0, b ^ 2)).b₈ = 4 * a * b ^ 2 ∧ (W (0, a, 0, 0, b ^ 2)).c₄ = 16 * a ^ 2 ∧ (W (0, a, 0, 0, b ^ 2)).c₆ = - 64 * a ^ 3 - 864 * b ^ 2 ∧ (W (0, a, 0, 0, b ^ 2)).Δ = - 16 * b ^ 2 * (4 * a ^ 3 + 27 * b ^ 2) ∧ (W (0, a, 0, 0, b ^ 2)).Δ ≠ 0 ∧ (W (0, a, 0, 0, b ^ 2)).Δ = b ^ 2 * (W (0, 0, 0, a, b)).Δ)) := by
  intro W a b x y U V P Q hb hd hx hy hxy hUV hU hV hPQ hP hQ
  simp [W, WeierstrassCurve.Affine.equation_iff] at hUV hPQ
  have d₁ : (W (0, 0, 0, a, b)).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    <;> ring
  have d₂ : (W (0, a, 0, 0, b ^ 2)).Δ = -16 * b ^ 2 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    <;> ring
  have h₁ : V ^ 2 = U ^ 3 + a * U + b := by linarith
  have h₂ : Q ^ 2 = P ^ 3 + a * P ^ 2 + b ^ 2 := by linarith
  have h₃ : (b * y / x ^ 3) ^ 2 = (b / x ^ 2) ^ 3 + a * (b / x ^ 2) ^ 2 + b ^ 2 := by
    rw [div_pow, mul_pow, hxy]
    field_simp
    <;> ring
  refine ⟨?_, ?_, ?_, ?_, div_ne_zero hb (pow_ne_zero _ hx),
    div_ne_zero (mul_ne_zero hb hy) (pow_ne_zero _ hx), ?_, ?_, ?_, h₃, h₁, ?_, h₂, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, d₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, d₂, ?_, ?_⟩
  · simp [W, WeierstrassCurve.Affine.equation_iff, hxy]
    <;> ring
  · simp [W, WeierstrassCurve.Affine.equation_iff, hxy]
    <;> ring
  · simp [W, WeierstrassCurve.Affine.equation_iff]
    <;> linarith [h₃]
  · simp [W, WeierstrassCurve.Affine.equation_iff]
    <;> linarith [h₃]
  · field_simp
  · field_simp
  · field_simp
  · rw [mul_pow, h₁]
    field_simp
    <;> ring
  · rw [h₂]
    field_simp
    <;> ring
  all_goals
    first
    | exact d₁.symm ▸ mul_ne_zero (by norm_num) hd
    | rw [d₁]; exact mul_ne_zero (by norm_num) hd
    | rw [d₂]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) hd
    | rw [d₁, d₂]; ring
    | simp [W, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.c₄,
        WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring
