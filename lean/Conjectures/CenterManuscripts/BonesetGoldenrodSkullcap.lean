import Mathlib

theorem Conjectures.CenterManuscripts.BonesetGoldenrodSkullcap : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a b c d e x y U V : ℚ, - (a ^ 2 - 4 * b) ^ 2 * (a ^ 2 * e - 4 * b * e + a * c * d - b * c ^ 2 - d ^ 2) - 8 * (a * c - 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 - 4 * b) * (a * c - 2 * d) * (c ^ 2 + 4 * e) ≠ 0 → 2 * y + a * x + c ≠ 0 → y ^ 2 + a * x * y + b * x ^ 2 + c * y + d * x = x ^ 3 + e → (W (a, - b, c, - d, e)).toAffine.Equation U V → 2 * V + a * U + c ≠ 0 → ((W (a, - b, c, - d, e)).toAffine.Equation x y ∧ (W (a, - b, c, - d, e)).toAffine.Equation x (- y - a * x - c) ∧ y - (- y - a * x - c) = 2 * y + a * x + c ∧ (2 * y + a * x + c) ^ 2 = 4 * x ^ 3 + (a ^ 2 - 4 * b) * x ^ 2 + 2 * (a * c - 2 * d) * x + (c ^ 2 + 4 * e) ∧ 4 * x ^ 3 + (a ^ 2 - 4 * b) * x ^ 2 + 2 * (a * c - 2 * d) * x + (c ^ 2 + 4 * e) ≠ 0 ∧ V ^ 2 + a * U * V + b * U ^ 2 + c * V + d * U = U ^ 3 + e ∧ (W (a, - b, c, - d, e)).toAffine.Equation U (- V - a * U - c) ∧ V - (- V - a * U - c) = 2 * V + a * U + c ∧ (2 * V + a * U + c) ^ 2 = 4 * U ^ 3 + (a ^ 2 - 4 * b) * U ^ 2 + 2 * (a * c - 2 * d) * U + (c ^ 2 + 4 * e) ∧ 4 * U ^ 3 + (a ^ 2 - 4 * b) * U ^ 2 + 2 * (a * c - 2 * d) * U + (c ^ 2 + 4 * e) ≠ 0 ∧ (W (a, - b, c, - d, e)).b₂ = a ^ 2 - 4 * b ∧ (W (a, - b, c, - d, e)).b₄ = a * c - 2 * d ∧ (W (a, - b, c, - d, e)).b₆ = c ^ 2 + 4 * e ∧ (W (a, - b, c, - d, e)).b₈ = a ^ 2 * e - 4 * b * e + a * c * d - b * c ^ 2 - d ^ 2 ∧ (W (a, - b, c, - d, e)).c₄ = a ^ 4 - 8 * a ^ 2 * b + 16 * b ^ 2 - 24 * a * c + 48 * d ∧ (W (a, - b, c, - d, e)).c₆ = - a ^ 6 + 12 * a ^ 4 * b - 48 * a ^ 2 * b ^ 2 + 64 * b ^ 3 + 36 * a ^ 3 * c - 72 * a ^ 2 * d - 144 * a * b * c + 288 * b * d - 216 * c ^ 2 - 864 * e ∧ (W (a, - b, c, - d, e)).Δ = - (a ^ 2 - 4 * b) ^ 2 * (a ^ 2 * e - 4 * b * e + a * c * d - b * c ^ 2 - d ^ 2) - 8 * (a * c - 2 * d) ^ 3 - 27 * (c ^ 2 + 4 * e) ^ 2 + 9 * (a ^ 2 - 4 * b) * (a * c - 2 * d) * (c ^ 2 + 4 * e) ∧ (W (a, - b, c, - d, e)).Δ ≠ 0 ∧ (W (a, - b, c, - d, e)).c₄ ^ 3 - (W (a, - b, c, - d, e)).c₆ ^ 2 = 1728 * (W (a, - b, c, - d, e)).Δ ∧ 4 * (W (a, - b, c, - d, e)).b₈ = (W (a, - b, c, - d, e)).b₂ * (W (a, - b, c, - d, e)).b₆ - (W (a, - b, c, - d, e)).b₄ ^ 2 ∧ (W (a, - b, c, - d, e)).c₄ = (W (a, - b, c, - d, e)).b₂ ^ 2 - 24 * (W (a, - b, c, - d, e)).b₄ ∧ (W (a, - b, c, - d, e)).c₆ = - (W (a, - b, c, - d, e)).b₂ ^ 3 + 36 * (W (a, - b, c, - d, e)).b₂ * (W (a, - b, c, - d, e)).b₄ - 216 * (W (a, - b, c, - d, e)).b₆ ∧ (W (a, - b, c, - d, e)).Δ = - (W (a, - b, c, - d, e)).b₂ ^ 2 * (W (a, - b, c, - d, e)).b₈ - 8 * (W (a, - b, c, - d, e)).b₄ ^ 3 - 27 * (W (a, - b, c, - d, e)).b₆ ^ 2 + 9 * (W (a, - b, c, - d, e)).b₂ * (W (a, - b, c, - d, e)).b₄ * (W (a, - b, c, - d, e)).b₆ ∧ (2 * y + a * x + c) ^ 2 = 4 * (x ^ 3 + e - b * x ^ 2 - d * x) + (a * x + c) ^ 2 ∧ (2 * V + a * U + c) ^ 2 = 4 * (U ^ 3 + e - b * U ^ 2 - d * U) + (a * U + c) ^ 2)) := by
  intro W a b c d e x y U V hΔ hy hxy hUV hV
  dsimp only [W] at hUV ⊢
  rw [WeierstrassCurve.Affine.equation_iff] at hUV
  have hx' : (2 * y + a * x + c) ^ 2 = 4 * x ^ 3 + (a ^ 2 - 4 * b) * x ^ 2 + 2 * (a * c - 2 * d) * x + (c ^ 2 + 4 * e) := by
    linear_combination 4 * hxy
  have hU' : (2 * V + a * U + c) ^ 2 = 4 * U ^ 3 + (a ^ 2 - 4 * b) * U ^ 2 + 2 * (a * c - 2 * d) * U + (c ^ 2 + 4 * e) := by
    linarith only [hUV]
  refine ⟨?_, ?_, ?_, hx', ?_, ?_, ?_, ?_, hU', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    linarith only [hxy]
  · rw [WeierstrassCurve.Affine.equation_iff]
    linarith only [hxy]
  · ring
  · rw [← hx']
    exact pow_ne_zero 2 hy
  · linarith only [hUV]
  · rw [WeierstrassCurve.Affine.equation_iff]
    linarith only [hUV]
  · ring
  · rw [← hU']
    exact pow_ne_zero 2 hV
  · simp only [WeierstrassCurve.b₂] <;> ring
  · simp only [WeierstrassCurve.b₄] <;> ring
  · simp only [WeierstrassCurve.b₆] <;> ring
  · simp only [WeierstrassCurve.b₈] <;> ring
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring
  · simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring
  · intro h
    apply hΔ
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at h
    linear_combination h
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring
  · simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring
  · simp only [WeierstrassCurve.c₄] <;> ring
  · simp only [WeierstrassCurve.c₆] <;> ring
  · simp only [WeierstrassCurve.Δ] <;> ring
  · linear_combination 4 * hxy
  · linarith only [hUV]
