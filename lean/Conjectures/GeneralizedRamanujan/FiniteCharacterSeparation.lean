import Mathlib

theorem Conjectures.GeneralizedRamanujan.FiniteCharacterSeparation : (by
  classical
  exact ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TotallyDisconnectedSpace A] [T2Space A] (χ : G →ₜ* A) (g : G),
    χ g = 1 ↔ (∀ ψ : G →ₜ* ℂˣ, (Set.range ψ).Finite →
      χ.toMonoidHom.ker ≤ ψ.toMonoidHom.ker → ψ g = 1)) := by
  classical
  intro G _ _ _ _ A _ _ _ _ _ χ g
  constructor
  · intro hg ψ _ hk
    exact hk (show g ∈ χ.toMonoidHom.ker from hg)
  intro h
  by_contra hg
  let R := χ.toMonoidHom.range
  let f : G →* R := χ.toMonoidHom.rangeRestrict
  have hf : Continuous f := χ.continuous.subtype_mk _
  letI : CompactSpace R := isCompact_iff_compactSpace.mp
    (show IsCompact (R : Set A) from isCompact_range χ.continuous)
  have hn : f g ≠ 1 := fun e => hg (congrArg Subtype.val e)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton (Set.mem_compl_singleton_iff.mpr (Ne.symm hn))
  let U := N.toOpenSubgroup
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : q (f g) ≠ 1 := fun e =>
    hN ((QuotientGroup.eq_one_iff (f g)).mp e) rfl
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (R ⧸ U.toSubgroup) ℂ hq
  have cq : Continuous q := QuotientGroup.continuous_mk
  have cp : Continuous φ := continuous_of_discreteTopology
  let ψ : G →ₜ* ℂˣ :=
    ⟨φ.comp (q.comp f), cp.comp (cq.comp hf)⟩
  apply hφ
  apply h ψ
  · exact (Set.finite_range φ).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨q (f x), rfl⟩)
  · intro x hx
    have ex : f x = 1 := Subtype.ext hx
    change φ (q (f x)) = 1
    rw [ex, map_one, map_one]
