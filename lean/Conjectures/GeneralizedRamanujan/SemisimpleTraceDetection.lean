import Mathlib

theorem Conjectures.GeneralizedRamanujan.SemisimpleTraceDetection : (by
  classical
  exact ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ Γ V), ρ.IsSemisimpleRepresentation →
    ∀ X : Module.End ℂ V, X ∈ Submodule.span ℂ (Set.range ρ) →
    ((∀ g : Γ, LinearMap.trace ℂ V (X * ρ g) = 0) ↔ X = 0)) := by
  classical
  intro Γ V _ _ _ _ ρ hs X hX
  constructor
  · intro ht
    have hr : Submodule.span ℂ (Set.range ρ) ≤
        LinearMap.range ρ.asAlgebraHom.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.of ℂ Γ g, ρ.asAlgebraHom_of g⟩
    obtain ⟨x, hx⟩ := hr hX
    change ρ.asAlgebraHom x = X at hx
    let _ : IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule :=
      (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hs
    let b := Module.finBasis ℂ V
    let v : Fin (Module.finrank ℂ V) → ρ.asModule :=
      fun i => ρ.asModuleEquiv.symm (b i)
    let P := Submodule.span (MonoidAlgebra ℂ Γ) {x • v}
    obtain ⟨Q, hQ⟩ := exists_isCompl P
    have hv : v ∈ P ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, he⟩ := Submodule.mem_sup.mp hv
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hp : x • v ∈ P := Submodule.subset_span (Set.mem_singleton _)
    have hd := congrArg (fun z => x • z) he
    simp only [smul_add] at hd
    have hw0 : x • w = 0 := by
      apply Submodule.disjoint_def.mp hQ.disjoint _ _ (Q.smul_mem x hw)
      rw [eq_sub_iff_add_eq'.mpr hd]
      exact P.sub_mem hp (P.smul_mem x (P.smul_mem y hp))
    rw [hw0, add_zero] at hd
    have hxy : X * ρ.asAlgebraHom y * X = X := by
      rw [← hx]
      apply b.ext
      intro i
      exact congrArg ρ.asModuleEquiv (congrFun hd i)
    have hi : IsIdempotentElem (X * ρ.asAlgebraHom y) := by
      unfold IsIdempotentElem
      rw [← mul_assoc, hxy]
    have hall (a : MonoidAlgebra ℂ Γ) :
        LinearMap.trace ℂ V (X * ρ.asAlgebraHom a) = 0 := by
      induction a using MonoidAlgebra.induction_on with
      | of g => rw [ρ.asAlgebraHom_of, ht]
      | add a c ha hc => rw [map_add, mul_add, map_add, ha, hc, add_zero]
      | smul r a ha => rw [map_smul, mul_smul_comm, map_smul, ha, smul_zero]
    have hz := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).mp (hall y)
    rw [hz, zero_mul] at hxy
    exact hxy.symm
  · rintro rfl g
    simp
