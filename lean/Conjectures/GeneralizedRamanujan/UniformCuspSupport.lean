import Mathlib
import Conjectures.GeneralizedRamanujan.BundleLevelTest

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.UniformCuspSupport : (by
  classical
  exact ∀ (F : Type) [Field F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (I : ResearchSupport.Defs.Ramanujan.C3.PureInnerIndex G.group)
    (J : ∀ i : I.I, i ≠ I.neutral → ResearchSupport.Defs.Ramanujan.C3.InnerPresentation (I.rep i))
    (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) [IsTopologicalGroup G.group.adelic],
    let bounded := fun (K : ResearchSupport.Defs.Ramanujan.C3.BundleLevel G.group.adelic)
      (a : ResearchSupport.Defs.Ramanujan.C3.InnerCocycle G.group) (P : ResearchSupport.Defs.Ramanujan.C3.InnerPresentation a) =>
        ∃ C : Set G.group.adelic, IsCompact C ∧
          ∀ f : G.group.adelic → ℂ,
            ResearchSupport.Defs.Ramanujan.C3.PeriodicLevel (P.rational k) Λ.subgroup K.group f →
            ResearchSupport.Defs.Ramanujan.C3.InnerCuspidal k P f → ∀ g, f g ≠ 0 →
            ∃ x ∈ P.rational k, ∃ z ∈ Λ.subgroup, ∃ c ∈ C, ∃ u ∈ K.group,
              g = x * z * c * u
    (ResearchSupport.Defs.Ramanujan.C3.BundleFinite (G := G) k I J Λ ↔
      ∀ K, bounded K _ (ResearchSupport.Defs.Ramanujan.C3.InnerPresentation.identity G.group) ∧
        ∀ i (h : i ≠ I.neutral), bounded K _ (J i h))) := by
  classical
  intro F _ n G k _ _ _ _ I J Λ _ bounded
  let : Finite I.I := I.finite
  have component (K : BundleLevel G.group.adelic) {a : InnerCocycle G.group}
      (P : InnerPresentation a) :
      FiniteDimensional ℂ (innerCuspSpace k P Λ K.group) ↔ bounded K a P := by
    let S : Set (G.group.adelic → ℂ) :=
      {f | PeriodicLevel (P.rational k) Λ.subgroup K.group f ∧ InnerCuspidal k P f}
    change FiniteDimensional ℂ (Submodule.span ℂ S) ↔ _
    let ev (g : G.group.adelic) : (G.group.adelic → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj g
    have extend (T : Set (G.group.adelic → ℂ)) (L : (G.group.adelic → ℂ) →ₗ[ℂ] ℂ)
        (h : ∀ f ∈ T, L f = 0) (f) (hf : f ∈ Submodule.span ℂ T) : L f = 0 :=
      (Submodule.span_le.mpr (show T ⊆ LinearMap.ker L from fun x hx => h x hx)) hf
    constructor
    · intro h
      have fg : (Submodule.span ℂ S).FG := Module.Finite.iff_fg.mp h
      obtain ⟨T, hT, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp fg
      choose s hs cover using fun t : ↥T => (hT t.property).1.2
      refine ⟨⋃ t, s t, (Set.finite_iUnion hs).isCompact, ?_⟩
      intro f hp hc g hg
      have hf : f ∈ Submodule.span ℂ (T : Set (G.group.adelic → ℂ)) := by
        rw [← he]
        exact Submodule.subset_span (show f ∈ S from ⟨hp, hc⟩)
      by_contra hn
      apply hg
      refine extend _ (ev g) ?_ f hf
      intro t ht
      change t g = 0
      by_contra htg
      obtain ⟨x,hx,z,hz,c,hc',u,hu,eq⟩ := cover ⟨t,ht⟩ g htg
      exact hn ⟨x,hx,z,hz,c,Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hc'⟩,u,hu,eq⟩
    · rintro ⟨C,hC,hcover⟩
      obtain ⟨s,hs,hsC⟩ := finiteCosetCover K.group K.op hC
      let : Finite ↥s := hs.to_subtype
      let E : (Submodule.span ℂ S) →ₗ[ℂ] (↥s → ℂ) :=
        { toFun := fun f t => f.val t.val
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      apply FiniteDimensional.of_injective E
      intro f b he
      apply Subtype.ext
      funext g
      by_cases h : ∃ y ∈ S, y g ≠ 0
      · obtain ⟨y,hy,hyg⟩ := h
        obtain ⟨x,hx,z,hz,c,hc,u,hu,eq⟩ := hcover y hy.1 hy.2 g hyg
        obtain ⟨t,ht,v,hv,rfl⟩ := hsC c hc
        have inv (w : Submodule.span ℂ S) : w.val g = w.val t := by
          apply sub_eq_zero.mp
          refine extend S (ev g - ev t) ?_ w.val w.property
          intro y hy
          change y g - y t = 0
          apply sub_eq_zero.mpr
          rw [eq, ← mul_assoc (x * z) t v, mul_assoc (x * z * t) v u]
          exact hy.1.1 x hx z hz t (v * u) (K.group.mul_mem hv hu)
        exact (inv f).trans ((congrFun he ⟨t,ht⟩).trans (inv b).symm)
      · have vanish (w : Submodule.span ℂ S) : w.val g = 0 := by
          refine extend S (ev g) ?_ w.val w.property
          exact fun y hy => Classical.byContradiction fun hn => h ⟨y,hy,hn⟩
        exact (vanish f).trans (vanish b).symm
  let D := fun U : Submodule ℂ (G.group.adelic → ℂ) => FiniteDimensional ℂ U
  have neutral (K : BundleLevel G.group.adelic) :
      D (cuspidalComponents k I J Λ K.group I.neutral) ↔
        bounded K _ (InnerPresentation.identity G.group) := by
    rw [cuspidalComponents, dif_pos rfl]
    exact component K (InnerPresentation.identity G.group)
  have other (K : BundleLevel G.group.adelic) (i : I.I) (hi : i ≠ I.neutral) :
      D (cuspidalComponents k I J Λ K.group i) ↔ bounded K _ (J i hi) := by
    rw [cuspidalComponents, dif_neg hi]
    exact component K (J i hi)
  constructor
  · intro hf K
    let : FiniteDimensional ℂ (CuspidalBundle k I J Λ K.group) := hf K
    have part (i : I.I) : FiniteDimensional ℂ (cuspidalComponents k I J Λ K.group i) :=
      FiniteDimensional.of_surjective
        (LinearMap.proj i : CuspidalBundle k I J Λ K.group →ₗ[ℂ] _) (LinearMap.proj_surjective i)
    exact ⟨(neutral K).mp (part I.neutral), fun i hi => (other K i hi).mp (part i)⟩
  · intro h K
    let : ∀ i, FiniteDimensional ℂ (cuspidalComponents k I J Λ K.group i) := by
      intro i
      by_cases hi : i = I.neutral
      · subst i
        exact (neutral K).mpr (h K).1
      · exact (other K i hi).mpr ((h K).2 i hi)
    unfold CuspidalBundle InnerSum
    infer_instance
