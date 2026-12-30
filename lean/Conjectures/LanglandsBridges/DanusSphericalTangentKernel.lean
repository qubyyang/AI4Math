import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem Conjectures.LanglandsBridges.DanusSphericalTangentKernel : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] [AddCommGroup W] [Module k W]
      (s : V ≃ₗ[k] V) (D : V →ₗ[k] W),
      let A := (LinearMap.id : V →ₗ[k] V) - s.toLinearMap
      LinearMap.ker (A.comp A) = LinearMap.ker A →
      D.comp A = 0 → (∀ x, s x = x → D x = 0 → x = 0) →
      LinearMap.ker D = LinearMap.range A ∧
        Module.finrank k (LinearMap.range D) = Module.finrank k (LinearMap.ker A)) := by
  intro k V W _ _ _ _ _ _ s D A hSquare hDA hSep
  have hDisjoint : Disjoint (LinearMap.range A) (LinearMap.ker A) := by
    refine Submodule.disjoint_def.mpr ?_
    intro x hxRange hxKer
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hxRange
    have hy : y ∈ LinearMap.ker (A.comp A) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact LinearMap.mem_ker.mp hxKer
    rw [hSquare] at hy
    exact LinearMap.mem_ker.mp hy
  have hRankA := LinearMap.finrank_range_add_finrank_ker A
  have hSup : LinearMap.range A ⊔ LinearMap.ker A = ⊤ :=
    Submodule.eq_top_of_disjoint _ _ (le_of_eq hRankA.symm) hDisjoint
  have hRangeInKer : LinearMap.range A ≤ LinearMap.ker D := by
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    apply LinearMap.mem_ker.mpr
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hDA y
  have hKerD : LinearMap.ker D = LinearMap.range A := by
    refine le_antisymm ?_ hRangeInKer
    intro x hx
    have hxSup : x ∈ LinearMap.range A ⊔ LinearMap.ker A := by
      rw [hSup]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxSup
    have hyD : D y = 0 := LinearMap.mem_ker.mp (hRangeInKer hy)
    have hzD : D z = 0 := by
      simpa only [map_add, hyD, zero_add] using (LinearMap.mem_ker.mp hx)
    have hzFixed : s z = z := by
      have hzA : A z = 0 := LinearMap.mem_ker.mp hz
      change z - s z = 0 at hzA
      exact (sub_eq_zero.mp hzA).symm
    simpa only [hSep z hzFixed hzD, add_zero] using hy
  refine ⟨hKerD, ?_⟩
  have hRankD := LinearMap.finrank_range_add_finrank_ker D
  rw [hKerD] at hRankD
  rw [add_comm] at hRankA
  exact Nat.add_right_cancel (hRankD.trans hRankA.symm)
