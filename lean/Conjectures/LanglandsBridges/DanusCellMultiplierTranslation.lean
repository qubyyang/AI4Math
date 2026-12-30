import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

theorem Conjectures.LanglandsBridges.DanusCellMultiplierTranslation : (by
  classical
  exact
    ∀ (k V U : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U]
      [Module k U] (P : V →ₗ[k] U) (F : V →ₗ[k] k)
      (D : Submodule k V),
      LinearMap.ker P ≤ LinearMap.ker F → D ≤ LinearMap.ker P →
      ∃ h : U →ₗ[k] k, ∃ e : (V × k) ≃ₗ[k] (V × k),
        (∀ x, e x = (x.1, x.2 + h (P x.1))) ∧
        (∀ x, F x = h (P x)) ∧
        (∀ x, x.1 ∈ D → e x = x)) := by
  classical
  intro k V U _ _ _ _ _ P F D hker hD
  obtain ⟨C, hC⟩ := (LinearMap.range P).exists_isCompl
  let project := (LinearMap.range P).projectionOnto C hC
  let Fq := (LinearMap.ker P).liftQ F hker
  let h : U →ₗ[k] k := Fq.comp (P.quotKerEquivRange.symm.toLinearMap.comp project)
  have hFactor (x : V) : F x = h (P x) := by
    change F x = Fq (P.quotKerEquivRange.symm (project (P x)))
    simp only [project, Submodule.projectionOnto_apply_of_mem_left hC (LinearMap.mem_range_self P x),
      LinearMap.quotKerEquivRange_symm_apply_image, Fq, Submodule.mkQ_apply, Submodule.liftQ_apply]
  let first := LinearMap.fst k V k
  let second := LinearMap.snd k V k
  let correction := (h.comp P).comp first
  let e : (V × k) ≃ₗ[k] (V × k) :=
    { __ := first.prod (second + correction)
      invFun := fun x => (x.1, x.2 - h (P x.1))
      left_inv := by
        intro x
        change (x.1, x.2 + h (P x.1) - h (P x.1)) = x
        exact Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := by
        intro x
        change (x.1, x.2 - h (P x.1) + h (P x.1)) = x
        exact Prod.ext rfl (sub_add_cancel _ _) }
  refine ⟨h, e, fun x => rfl, hFactor, ?_⟩
  intro x hx
  have hp : P x.1 = 0 := LinearMap.mem_ker.mp (hD hx)
  change (x.1, x.2 + h (P x.1)) = x
  exact Prod.ext rfl (by rw [hp, map_zero, add_zero])
