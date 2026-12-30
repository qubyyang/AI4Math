import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem Conjectures.LanglandsBridges.DanusAuxiliaryDualBasis : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (B : Module.End k V),
      Module.finrank k V = 6 → B^2 = 0 → Module.finrank k (LinearMap.range B) = 3 →
      ∃ e : V ≃ₗ[k] ((Fin 3 → k) × (Fin 3 → k)),
        ∀ x, e (B x) = (0, (e x).1)) := by
  intro k V _ _ _ _ B hV hsq hR
  classical
  have hcomp : B.comp B = 0 := by
    simpa only [pow_two, Module.End.mul_eq_comp] using hsq
  have hkill (a : LinearMap.range B) : B (a : V) = 0 := by
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp a.property
    rw [← hx]
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hcomp x
  obtain ⟨s, hs⟩ :=
    B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  have hsection (a : LinearMap.range B) : B (s a) = (a : V) :=
    congrArg (fun y : LinearMap.range B => (y : V)) (LinearMap.congr_fun hs a)
  let F : (LinearMap.range B × LinearMap.range B) →ₗ[k] V :=
    s.coprod (LinearMap.range B).subtype
  have hF (p : LinearMap.range B × LinearMap.range B) : F p = s p.1 + (p.2 : V) := rfl
  have hfirst (p : LinearMap.range B × LinearMap.range B) : B (F p) = (p.1 : V) := by
    rw [hF, map_add, hsection, hkill, add_zero]
  have hinj : Function.Injective F := by
    intro a b hab
    have h₁ : a.1 = b.1 := by
      apply Subtype.ext
      simpa only [hfirst] using congrArg (fun y : V => B y) hab
    have h₂ : a.2 = b.2 := by
      rw [hF a, hF b, h₁] at hab
      exact Subtype.ext (add_left_cancel hab)
    exact Prod.ext h₁ h₂
  have hdim : Module.finrank k (LinearMap.range B × LinearMap.range B) =
      Module.finrank k V := by
    rw [Module.finrank_prod, hR, hV]
  let d := F.linearEquivOfInjective hinj hdim
  have hd (p : LinearMap.range B × LinearMap.range B) : d p = F p :=
    LinearMap.linearEquivOfInjective_apply hinj hdim p
  have haction (x : V) : d.symm (B x) = (0, (d.symm x).1) := by
    apply d.injective
    rw [d.apply_symm_apply, hd, hF]
    change B x = s 0 + ((d.symm x).1 : V)
    rw [map_zero, zero_add]
    have hx := hfirst (d.symm x)
    rw [← hd (d.symm x), d.apply_symm_apply] at hx
    exact hx
  let c : LinearMap.range B ≃ₗ[k] (Fin 3 → k) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hR, Module.finrank_fin_fun])
  refine ⟨d.symm.trans (c.prodCongr c), ?_⟩
  intro x
  change c.prodCongr c (d.symm (B x)) = (0, (c.prodCongr c (d.symm x)).1)
  rw [haction]
  simp only [LinearEquiv.prodCongr_apply, map_zero]
