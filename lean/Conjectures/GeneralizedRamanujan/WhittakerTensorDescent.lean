import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Defs

/--
The Whittaker-functional descent step in C3 (generic temperedness) of the
manuscript, [§4, line 332](https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L332).
The spanning hypothesis gives a slice on which the functional is nonzero.
Restricting to this slice passes the given equivariance to the resulting
functional on `V`.
-/
theorem Conjectures.GeneralizedRamanujan.WhittakerTensorDescent : (by
  classical
  exact ∀ (G : Type) [Group G] (V W U : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] (B : V →ₗ[ℂ] W →ₗ[ℂ] U) (L : U →ₗ[ℂ] ℂ) (ρ : G →* Module.End ℂ V) (χ : G →* ℂˣ), Submodule.span ℂ {u | ∃ v w, B v w = u} = ⊤ → L ≠ 0 → (∀ g v w, L (B (ρ g v) w) = (χ g : ℂ) * L (B v w)) → ∃ w, ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ v, l v = L (B v w)) ∧ ∀ g v, l (ρ g v) = (χ g : ℂ) * l v) := by
  classical
  intro G _ V W U _ _ _ _ _ _ B L ρ χ hspan hL hequiv
  have hpair : ∃ v w, L (B v w) ≠ 0 := by
    by_contra hnone
    have hle : Submodule.span ℂ {u | ∃ v w, B v w = u} ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, w, rfl⟩
      exact LinearMap.mem_ker.mpr (by
        by_contra hne
        exact hnone ⟨v, w, hne⟩)
    rw [hspan] at hle
    apply hL
    apply LinearMap.ext
    intro u
    rw [LinearMap.zero_apply]
    exact LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := u)))
  obtain ⟨v, w, hvw⟩ := hpair
  refine ⟨w, L.comp (B.flip w), ?_, ?_, ?_⟩
  · intro hz
    apply hvw
    change (L.comp (B.flip w)) v = 0
    rw [hz, LinearMap.zero_apply]
  · intro x
    rfl
  · intro g x
    exact hequiv g x w
