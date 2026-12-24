import Mathlib

theorem Conjectures.CenterManuscripts.HighResidueMapUnique : (by
  classical
  exact let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; ∀ (F : Type) [Field F] [Algebra ℚ F], ∀ (w : V F) (f g : ↥w.1 →ₐ[ℚ] ℚ), f = g) := by
  intro V F _ _ w f g
  apply AlgHom.ext
  intro a
  by_contra h
  let x := a - algebraMap ℚ ↥w.1 (f a)
  let y := a - algebraMap ℚ ↥w.1 (g a)
  have hfx : f x = 0 := by
    change f (a - algebraMap ℚ ↥w.1 (f a)) = 0
    rw [map_sub, f.commutes]
    exact sub_self (f a)
  have hgy : g y = 0 := by
    change g (a - algebraMap ℚ ↥w.1 (g a)) = 0
    rw [map_sub, g.commutes]
    exact sub_self (g a)
  have hgx : g x ≠ 0 := by
    change g (a - algebraMap ℚ ↥w.1 (f a)) ≠ 0
    rw [map_sub, g.commutes]
    exact sub_ne_zero.mpr (Ne.symm h)
  have hfy : f y ≠ 0 := by
    change f (a - algebraMap ℚ ↥w.1 (g a)) ≠ 0
    rw [map_sub, f.commutes]
    exact sub_ne_zero.mpr h
  have hx : (x : F) ≠ 0 := by
    intro e
    have ex : x = 0 := Subtype.ext e
    exact hgx (by rw [ex, map_zero])
  have hy : (y : F) ≠ 0 := by
    intro e
    have ey : y = 0 := Subtype.ext e
    exact hfy (by rw [ey, map_zero])
  rcases w.2.2 ((x : F) / (y : F)) with hz | hz
  · let z : ↥w.1 := ⟨(x : F) / (y : F), hz⟩
    have e : x = z * y := by
      apply Subtype.ext
      exact (div_mul_cancel₀ (x : F) hy).symm
    exact hgx (by rw [e, map_mul, hgy, mul_zero])
  · rw [inv_div] at hz
    let z : ↥w.1 := ⟨(y : F) / (x : F), hz⟩
    have e : y = z * x := by
      apply Subtype.ext
      exact (div_mul_cancel₀ (y : F) hx).symm
    exact hfy (by rw [e, map_mul, hfx, mul_zero])
