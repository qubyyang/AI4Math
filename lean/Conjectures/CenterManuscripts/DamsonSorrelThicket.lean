import Mathlib

theorem Conjectures.CenterManuscripts.DamsonSorrelThicket : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (c : ℤ × ℤ × ℤ × ℤ × ℤ), (∀ (x y : ℤ), (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation (x : ℚ) (y : ℚ) ↔ y ^ 2 + c.1 * x * y + c.2.2.1 * y = x ^ 3 + c.2.1 * x ^ 2 + c.2.2.2.1 * x + c.2.2.2.2) ∧ (∀ (x y : ℤ) (n : ℕ), y ^ 2 + c.1 * x * y + c.2.2.1 * y = x ^ 3 + c.2.1 * x ^ 2 + c.2.2.2.1 * x + c.2.2.2.2 → (y : ZMod n) ^ 2 + (c.1 : ZMod n) * (x : ZMod n) * (y : ZMod n) + (c.2.2.1 : ZMod n) * (y : ZMod n) = (x : ZMod n) ^ 3 + (c.2.1 : ZMod n) * (x : ZMod n) ^ 2 + (c.2.2.2.1 : ZMod n) * (x : ZMod n) + (c.2.2.2.2 : ZMod n)) ∧ (∀ (n : ℕ), (∀ (u v : ZMod n), v ^ 2 + (c.1 : ZMod n) * u * v + (c.2.2.1 : ZMod n) * v ≠ u ^ 3 + (c.2.1 : ZMod n) * u ^ 2 + (c.2.2.2.1 : ZMod n) * u + (c.2.2.2.2 : ZMod n)) → ∀ (x y : ℤ), ¬ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation (x : ℚ) (y : ℚ))) := by
  intro W c
  have hEq (x y : ℤ) :
      (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation (x : ℚ) (y : ℚ) ↔
      y ^ 2 + c.1 * x * y + c.2.2.1 * y = x ^ 3 + c.2.1 * x ^ 2 + c.2.2.2.1 * x + c.2.2.2.2 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [W]
    norm_cast
  refine ⟨hEq, ?_, ?_⟩
  · intro x y n h
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow] using
      congrArg (fun z : ℤ => (z : ZMod n)) h
  · intro n hn x y h
    apply hn (x : ZMod n) (y : ZMod n)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow] using
      congrArg (fun z : ℤ => (z : ZMod n)) ((hEq x y).mp h)
