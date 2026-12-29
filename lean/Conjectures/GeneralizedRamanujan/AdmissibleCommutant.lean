import Mathlib
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

open ResearchSupport.Defs.Ramanujan.C3.GroupModel

theorem Conjectures.GeneralizedRamanujan.AdmissibleCommutant : (by
  classical
  exact ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (H : Subgroup A), IsCompact (H : Set A) → IsOpen (H : Set A) →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (π : A →* Module.End ℂ V), ResearchSupport.Defs.Ramanujan.C3.GroupModel.SmoothAdmissibleUnitary π →
      ∃! χ : Subalgebra.centralizer ℂ (Set.range π) →ₐ[ℂ] ℂ,
        ∀ T x, T.val x = χ T • x) := by
  classical
  intro A _ _ _ H hc ho V _ _ π hp
  obtain ⟨⟨hnt, hirr⟩, hs, _, _, hadm⟩ := hp
  letI : Nontrivial V := hnt
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S : Subgroup A :=
    { carrier := {a | π a v = v}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change π a v = v at ha
        change π b v = v at hb
        change π (a * b) v = v
        rw [map_mul, mul_apply_eq_comp, hb, ha]
      inv_mem' := by
        intro a ha
        change π a v = v at ha
        change π a⁻¹ v = v
        calc
          _ = π a⁻¹ (π a v) := by rw [ha]
          _ = v := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl }
  have hS : IsOpen (S : Set A) := hs v
  let W := fixedSpace π (H ⊓ S)
  letI : FiniteDimensional ℂ W :=
    hadm (H ⊓ S) (ho.inter hS) (hc.inter_right (S.isClosed_of_isOpen hS))
  have hvW : v ∈ W := fun _ ha => ha.2
  letI : Nontrivial W :=
    ⟨⟨⟨v, hvW⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  let C := Subalgebra.centralizer ℂ (Set.range π)
  let f := Algebra.ofId ℂ C
  have surj : Function.Surjective f := by
    intro T
    have comm (a : A) (x : V) : π a (T.val x) = T.val (π a x) := by
      have e : π a * T.val = T.val * π a :=
        (Subalgebra.mem_centralizer_iff ℂ).mp T.property _ ⟨a, rfl⟩
      exact DFunLike.congr_fun e x
    have stable : ∀ x ∈ W, T.val x ∈ W := by
      intro x hx a ha
      change π a (T.val x) = T.val x
      rw [comm, hx a ha]
    obtain ⟨c, he⟩ := Module.End.exists_eigenvalue (T.val.restrict stable)
    obtain ⟨w, hw, hn⟩ := he.exists_hasEigenvector
    have hw' : w.val ∈ Module.End.eigenspace T.val c := by
      apply Module.End.mem_eigenspace_iff.mpr
      exact congrArg (fun y : W => y.val) (Module.End.mem_eigenspace_iff.mp hw)
    have inv : ∀ a x, x ∈ Module.End.eigenspace T.val c →
        π a x ∈ Module.End.eigenspace T.val c := by
      intro a x hx
      rw [Module.End.mem_eigenspace_iff, ← comm, Module.End.mem_eigenspace_iff.mp hx, map_smul]
    rcases hirr _ inv with h | h
    · rw [h, Submodule.mem_bot] at hw'
      exact (hn (Subtype.ext hw')).elim
    · refine ⟨c, ?_⟩
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      change c • x = T.val x
      exact (Module.End.mem_eigenspace_iff.mp (show x ∈ Module.End.eigenspace T.val c by
        rw [h]; exact Submodule.mem_top)).symm
  have inj : Function.Injective f := by
    intro a b hab
    apply smul_left_injective ℂ hv
    exact congrArg (fun T : C => T.val v) hab
  let e := AlgEquiv.ofBijective f ⟨inj, surj⟩
  refine ⟨e.symm.toAlgHom, ?_, ?_⟩
  · intro T x
    exact congrArg (fun U : C => U.val x) (e.apply_symm_apply T).symm
  · intro χ _
    apply AlgHom.ext
    intro T
    obtain ⟨c, rfl⟩ := surj T
    exact (χ.commutes c).trans (e.symm.toAlgHom.commutes c).symm
