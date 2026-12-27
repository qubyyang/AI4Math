import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-- Volume II, V5, line 106 (C3 generic temperedness): the invariant complement
supplied separately by complete reducibility provides a fixed origin in the
affine fiber with homogeneous coordinate `1`. -/
theorem Conjectures.GeneralizedRamanujan.AffineFiberOrigin : (by
  classical
  exact ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (p : V →ₗ[ℂ] ℂ), p ≠ 0 → (∀ g v, p (ρ g v) = p v) → (∃ S : Submodule ℂ V, IsCompl (LinearMap.ker p) S ∧ ∀ g v, v ∈ S → ρ g v ∈ S) → ∃ v, p v = 1 ∧ ∀ g, ρ g v = v) := by
  classical
  intro G V _ _ _ ρ p hp hinvariant hcomplement
  obtain ⟨S, hcompl, hstable⟩ := hcomplement
  have hex : ∃ x : V, p x ≠ 0 := by
    by_contra h
    apply hp
    apply LinearMap.ext
    intro x
    change p x = 0
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  have hx_sup : x ∈ LinearMap.ker p ⊔ S := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨k, hk, s, hs, hks⟩ := Submodule.mem_sup.mp hx_sup
  have hps : p s = p x := by
    rw [← hks, map_add, LinearMap.mem_ker.mp hk, zero_add]
  have hps_ne : p s ≠ 0 := hps ▸ hx
  let v : V := (p s)⁻¹ • s
  have hvS : v ∈ S := S.smul_mem _ hs
  have hv : p v = 1 := by
    change p ((p s)⁻¹ • s) = 1
    rw [p.map_smul, smul_eq_mul, inv_mul_cancel₀ hps_ne]
  refine ⟨v, hv, ?_⟩
  intro g
  have hinj : Set.InjOn p S :=
    LinearMap.disjoint_ker_iff_injOn.mp hcompl.disjoint.symm
  exact hinj (hstable g v hvS) hvS (hinvariant g v)
