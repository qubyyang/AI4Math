import Mathlib.Algebra.Group.Subgroup.Map

/-- The subgroup pullback step in §05, “Nonlinear Transfer,” of
*Function-Field Ramanujan and Reciprocity*. A homomorphism preserves the
relation defined by membership of `x⁻¹ * y` in the subgroup under the stated
inclusion. Reflection is equivalent to the reverse inclusion, as seen by
taking `x = 1`.

Manuscript: https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/05-nonlinear-transfer/paper.md
-/
theorem Conjectures.Langlands.CentralQuotient : (by
  classical
  exact ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (A : Subgroup G) (B : Subgroup H), A ≤ B.comap f → (∀ x y : G, x⁻¹*y ∈ A → (f x)⁻¹*f y ∈ B) ∧ ((∀ x y : G, (f x)⁻¹*f y ∈ B → x⁻¹*y ∈ A) ↔ B.comap f ≤ A)) := by
  intro G H _ _ f A B hAB
  have mem_comap_iff (x y : G) :
      x⁻¹ * y ∈ B.comap f ↔ (f x)⁻¹ * f y ∈ B := by
    rw [Subgroup.mem_comap, map_mul, map_inv]
  constructor
  · intro x y hxy
    exact (mem_comap_iff x y).mp (hAB hxy)
  · constructor
    · intro hreflect z hz
      have h₁z : (1 : G)⁻¹ * z ∈ B.comap f := by
        simpa only [inv_one, one_mul] using hz
      simpa only [inv_one, one_mul] using hreflect 1 z ((mem_comap_iff 1 z).mp h₁z)
    · intro hBA x y hxy
      exact hBA ((mem_comap_iff x y).mpr hxy)
