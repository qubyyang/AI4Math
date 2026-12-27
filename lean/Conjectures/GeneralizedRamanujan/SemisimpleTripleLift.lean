import Mathlib.Algebra.Lie.Sl2
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Semisimple

/-- The `sl₂` triple lifting step for C3 generic temperedness in
`04-temperedness/paper.md` at line 336 of the fixed manuscript revision
`9eae387a1d9a97f76bf88f0f92381f17e39277b2`.
The grading element from Volume II, V5, line 106 is an input. Semisimplicity
gives a grading-invariant complement to the kernel of the raising action,
and Jacobi forces the lift in that complement to have weight `-2`. -/
theorem Conjectures.GeneralizedRamanujan.SemisimpleTripleLift : (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] (h e : L), h ≠ 0 → ⁅h,e⁆ = (2 : ℂ) • e → (LieAlgebra.ad ℂ L h).IsSemisimple → (∃ x : L, ⁅e,x⁆ = h) → ∃ f : L, IsSl2Triple h e f) := by
  intro L _ _ _ h e hh he hss hex
  obtain ⟨x, hx⟩ := hex
  let A : Module.End ℂ L := LieAlgebra.ad ℂ L h
  let K : Submodule ℂ L := LinearMap.ker (LieAlgebra.ad ℂ L e)
  have jacobi (y : L) :
      ⁅h, ⁅e, y⁆⁆ = (2 : ℂ) • ⁅e, y⁆ + ⁅e, ⁅h, y⁆⁆ := by
    rw [leibniz_lie h e y, he, smul_lie]
  have hK : K ∈ A.invtSubmodule := by
    refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem A).mpr ?_
    intro y hy
    change ⁅e, y⁆ = 0 at hy
    change ⁅e, ⁅h, y⁆⁆ = 0
    simpa only [hy, lie_zero, smul_zero, zero_add] using (jacobi y).symm
  have hA : A.IsSemisimple := hss
  obtain ⟨W, hW, hKW⟩ := Module.End.isSemisimple_iff.mp hA K hK
  have hxKW : x ∈ K ⊔ W := by
    rw [hKW.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨k, hk, f, hf, hkf⟩ := Submodule.mem_sup.mp hxKW
  change ⁅e, k⁆ = 0 at hk
  have hef : ⁅e, f⁆ = h := by
    simpa only [← hkf, lie_add, hk, zero_add] using hx
  have hhf : ⁅h, f⁆ ∈ W :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem A).mp hW f hf
  have hweightK : (2 : ℂ) • f + ⁅h, f⁆ ∈ K := by
    change ⁅e, (2 : ℂ) • f + ⁅h, f⁆⁆ = 0
    rw [lie_add, lie_smul]
    simpa only [hef, lie_self] using (jacobi f).symm
  have hweightW : (2 : ℂ) • f + ⁅h, f⁆ ∈ W :=
    W.add_mem (W.smul_mem (2 : ℂ) hf) hhf
  have hweight := Submodule.disjoint_def.mp hKW.disjoint _ hweightK hweightW
  have hnegative : ⁅h, f⁆ = -((2 : ℂ) • f) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hweight)
  exact ⟨f, hh, hef, by simpa only [two_smul, two_nsmul] using he,
    by simpa only [two_smul, two_nsmul] using hnegative⟩
