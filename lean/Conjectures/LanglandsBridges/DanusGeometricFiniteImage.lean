import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.Compact

theorem Conjectures.LanglandsBridges.DanusGeometricFiniteImage : (by
  classical
  exact
    ∀ (W C P : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      [Group C] [TopologicalSpace C] (B : W →* C) (N : Subgroup W)
      (I : P → Subgroup W),
      Continuous B → IsCompact (N : Set W) →
      (∀ U : Set W, IsOpen U → 1 ∈ U →
        ∃ K : Subgroup W, IsOpen (K : Set W) ∧ (K : Set W) ⊆ U) →
      (∃ O : Set C, IsOpen O ∧ 1 ∈ O ∧
        ∀ H : Subgroup C, (H : Set C) ⊆ O → H = ⊥) →
      (∀ U : Set W, IsOpen U → 1 ∈ U → {v | ¬ (I v : Set W) ⊆ U}.Finite) →
      IsOpen (B.ker : Set W) ∧ Set.Finite (B '' (N : Set W)) ∧
      {v | ¬ I v ≤ B.ker}.Finite) := by
  classical
  intro W C P _ _ _ _ _ B N I hB hN hBasis hNoSmallSubgroups hInertia
  obtain ⟨O, hO, hOne, hTrivial⟩ := hNoSmallSubgroups
  have hOnePreimage : (1 : W) ∈ B ⁻¹' O := by
    simpa only [Set.mem_preimage, map_one] using hOne
  obtain ⟨K, hK, hKU⟩ := hBasis (B ⁻¹' O) (hB.isOpen_preimage O hO) hOnePreimage
  have hMap : K.map B = ⊥ := by
    apply hTrivial
    intro y hy
    change y ∈ K.map B at hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact hKU hx
  have hKker : K ≤ B.ker := (Subgroup.map_eq_bot_iff K).mp hMap
  have hKer : IsOpen (B.ker : Set W) := Subgroup.isOpen_mono hKker hK
  refine ⟨hKer, ?_, ?_⟩
  · let V (x : W) : Set W := (fun k : W => x * k) '' (B.ker : Set W)
    have hV (x : W) : IsOpen (V x) := isOpenMap_mul_left x _ hKer
    have hCover : (N : Set W) ⊆ ⋃ x, V x := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      exact ⟨1, B.ker.one_mem, mul_one x⟩
    obtain ⟨t, ht⟩ := hN.elim_finite_subcover V hV hCover
    refine (t.finite_toSet.image (B : W → C)).subset ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (Set.mem_image (B : W → C) (N : Set W) y).mp hy
    obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp (ht hx)
    change x ∈ (fun k : W => a * k) '' (B.ker : Set W) at hax
    obtain ⟨k, hk, rfl⟩ := (Set.mem_image _ _ _).mp hax
    exact ⟨a, ha, by rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one]⟩
  · exact hInertia (B.ker : Set W) hKer B.ker.one_mem
