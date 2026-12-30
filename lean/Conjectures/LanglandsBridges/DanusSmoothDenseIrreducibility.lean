import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

theorem Conjectures.LanglandsBridges.DanusSmoothDenseIrreducibility : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]
      (ρ : Representation ℂ G V) (F : I → Submodule ℂ V)
      [∀ i, FiniteDimensional ℂ (F i)] (p : I → V →L[ℂ] V),
      (∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) →
        U ≠ ⊥ → Dense (U : Set V)) →
      (∀ i, LinearMap.range (p i).toLinearMap = F i) →
      (∀ i x, p i x ∈ Submodule.span ℂ (Set.range (fun g => ρ g x))) →
      let S := ⨆ i, F i
      (∀ g x, x ∈ S → ρ g x ∈ S) →
      ∀ U : Submodule ℂ V, U ≤ S → (∀ g x, x ∈ U → ρ g x ∈ U) →
        U ≠ ⊥ → (∀ i, U.map (p i).toLinearMap = F i) ∧ U = S) := by
  intro G V I _ _ _ ρ F finiteF p hDense hRange hOrbit
  dsimp only
  intro _ U hUS hU hU0
  have denseU : Dense (U : Set V) := hDense U hU hU0
  have image_eq (i : I) : U.map (p i).toLinearMap = F i := by
    have hle : U.map (p i).toLinearMap ≤ F i := by
      rw [← hRange i]
      exact LinearMap.map_le_range
    letI : FiniteDimensional ℂ (F i) := finiteF i
    letI : FiniteDimensional ℂ (U.map (p i).toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    have closedImage : IsClosed (U.map (p i).toLinearMap : Set V) :=
      Submodule.isClosed_of_finiteDimensional _
    have mapsU : Set.MapsTo (p i) (U : Set V) (U.map (p i).toLinearMap : Set V) := by
      intro x hx
      exact Submodule.mem_map_of_mem hx
    have mapsClosure := mapsU.closure (p i).continuous
    rw [closedImage.closure_eq] at mapsClosure
    refine le_antisymm hle ?_
    rw [← hRange i]
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    exact mapsClosure (denseU x)
  refine ⟨image_eq, le_antisymm hUS ?_⟩
  apply iSup_le
  intro i
  rw [← image_eq i]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have hspan : Submodule.span ℂ (Set.range (fun g => ρ g x)) ≤ U := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨g, rfl⟩ := hz
    exact hU g x hx
  exact hspan (hOrbit i x)
