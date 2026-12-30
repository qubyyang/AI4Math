import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RepresentationTheory.Basic

theorem Conjectures.LanglandsBridges.DanusOrthogonalCuspSection : (by
  classical
  exact
    ∀ (G V W I : Type) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
      (K : I → Subgroup G) (F : I → Submodule ℂ V) [∀ i, FiniteDimensional ℂ (F i)]
      (q : V →ₗ[ℂ] W),
      (∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) →
      (∀ i v, v ∈ F i ↔ ∀ g ∈ K i, ρ g v = v) →
      (∀ v, ∃ i, v ∈ F i) →
      (∀ i v, ∃ w ∈ F i,
        w ∈ Submodule.span ℂ (Set.range fun g : ↥(K i) => ρ g.val v) ∧
        ∀ x ∈ F i, inner ℂ w x = inner ℂ v x) →
      Function.Surjective q → (∀ g x, q (ρ g x) = τ g (q x)) →
      ∃! s : W →ₗ[ℂ] V, (∀ w, q (s w) = w) ∧
        LinearMap.range s = (LinearMap.ker q)ᗮ ∧
        (∀ g w, s (τ g w) = ρ g (s w)) ∧
        ∀ i w, (s w ∈ F i ↔ ∀ g ∈ K i, τ g w = w)) := by
  classical
  intro G V W I _ _ _ _ _ ρ τ K F hfinite q hunit hfix hcover havg hsurj hequiv
  let N : Submodule ℂ V := LinearMap.ker q
  have hker (g : G) {v : V} (hv : v ∈ N) : ρ g v ∈ N := by
    have hqv : q v = 0 := (LinearMap.mem_ker (f := q)).1 hv
    exact (LinearMap.mem_ker (f := q)).2 (by rw [hequiv, hqv, map_zero])
  have hperp (g : G) {v : V} (hv : v ∈ Nᗮ) : ρ g v ∈ Nᗮ := by
    refine (N.mem_orthogonal _).2 ?_
    intro u hu
    calc
      inner ℂ u (ρ g v) = inner ℂ (ρ g (ρ g⁻¹ u)) (ρ g v) := by
        rw [Representation.self_inv_apply]
      _ = inner ℂ (ρ g⁻¹ u) v := hunit g _ _
      _ = 0 := (N.mem_orthogonal v).1 hv _ (hker g⁻¹ hu)
  have hinj : Set.InjOn q (Nᗮ : Set V) :=
    (LinearMap.disjoint_ker_iff_injOn (f := q)).mp N.orthogonal_disjoint.symm
  let r : ↥(Nᗮ) →ₗ[ℂ] W := q.comp (Nᗮ).subtype
  have hr : Function.Bijective r := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj x.property y.property hxy)
    · intro w
      obtain ⟨v, hvq⟩ := hsurj w
      obtain ⟨i, hvF⟩ := hcover v
      let L : Submodule ℂ V := N ⊓ F i
      letI : FiniteDimensional ℂ (F i) := hfinite i
      letI : FiniteDimensional ℂ L := Submodule.finiteDimensional_inf_right N (F i)
      letI : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
      obtain ⟨y, hyL, hzL⟩ :=
        Submodule.HasOrthogonalProjection.exists_orthogonal (K := L) v
      have hy : y ∈ N ∧ y ∈ F i := Submodule.mem_inf.mp hyL
      have hzF : v - y ∈ F i := (F i).sub_mem hvF hy.2
      have hzN : v - y ∈ Nᗮ := by
        refine (N.mem_orthogonal _).2 ?_
        intro u hu
        obtain ⟨a, haF, haSpan, haInner⟩ := havg i u
        have hspan : Submodule.span ℂ (Set.range fun g : ↥(K i) => ρ g.val u) ≤ N := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨g, rfl⟩
          exact hker g.val hu
        have haL : a ∈ L := Submodule.mem_inf.mpr ⟨hspan haSpan, haF⟩
        exact (haInner (v - y) hzF).symm.trans ((L.mem_orthogonal _).1 hzL a haL)
      refine ⟨⟨v - y, hzN⟩, ?_⟩
      change q (v - y) = w
      rw [map_sub, (LinearMap.mem_ker (f := q)).1 hy.1, sub_zero, hvq]
  let e : ↥(Nᗮ) ≃ₗ[ℂ] W := LinearEquiv.ofBijective r hr
  let s : W →ₗ[ℂ] V := (Nᗮ).subtype.comp e.symm.toLinearMap
  have hmem (w : W) : s w ∈ Nᗮ := (e.symm w).property
  have hright (w : W) : q (s w) = w := by
    change r (e.symm w) = w
    exact LinearEquiv.apply_ofBijective_symm_apply r (h := hr) w
  have hrange : LinearMap.range s = Nᗮ := by
    apply le_antisymm
    · intro v hv
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
      exact hmem w
    · intro v hv
      exact LinearMap.mem_range.mpr ⟨q v, hinj (hmem (q v)) hv (hright (q v))⟩
  have haction (g : G) (w : W) : s (τ g w) = ρ g (s w) := by
    refine hinj (hmem (τ g w)) (hperp g (hmem w)) ?_
    rw [hright, hequiv, hright]
  refine ⟨s, ⟨hright, hrange, haction, ?_⟩, ?_⟩
  · intro i w
    constructor
    · intro hw g hg
      have h := (hfix i (s w)).1 hw g hg
      calc
        τ g w = q (ρ g (s w)) := by rw [hequiv, hright]
        _ = w := (congrArg (fun v : V => q v) h).trans (hright w)
    · intro hw
      apply (hfix i (s w)).2
      intro g hg
      rw [← haction g w, hw g hg]
  · intro t ht
    apply LinearMap.ext
    intro w
    have htw : t w ∈ Nᗮ := by
      rw [← ht.2.1]
      exact LinearMap.mem_range_self t w
    exact hinj htw (hmem w) ((ht.1 w).trans (hright w).symm)
