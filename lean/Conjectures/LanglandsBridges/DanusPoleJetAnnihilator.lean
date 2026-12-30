import Mathlib.LinearAlgebra.Dual.Lemmas

theorem Conjectures.LanglandsBridges.DanusPoleJetAnnihilator : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (B : V ≃ₗ[k] Module.Dual k V) (r : I → ℕ) (v : ∀ i, Fin (r i) → V)
      (U : Submodule k V),
      let W := U ⊔ Submodule.span k (Set.range (fun j : Σ i, Fin (r i) => v j.1 j.2))
      (W = ⊤ ↔ (∀ x : V, (∀ u ∈ U, B x u = 0) →
        (∀ i j, B x (v i j) = 0) → x = 0)) ∧
      ∃ s : Finset (Σ i, Fin (r i)), s.card = Module.finrank k (V ⧸ U) -
        Module.finrank k (V ⧸ W) ∧
        W = U ⊔ Submodule.span k ((fun j => v j.1 j.2) '' (s : Set (Σ i, Fin (r i))))) := by
  classical
  intro k V I _ _ _ _ B r v U W
  let column : (Σ i, Fin (r i)) → V := fun j => v j.1 j.2
  have hUW : U ≤ W :=
    show U ≤ U ⊔ Submodule.span k (Set.range column) from le_sup_left
  constructor
  · have hann (x : V) : B x ∈ W.dualAnnihilator ↔
        (∀ u ∈ U, B x u = 0) ∧ (∀ i j, B x (v i j) = 0) := by
      rw [Submodule.mem_dualAnnihilator]
      constructor
      · intro h
        refine ⟨fun u hu => h u (hUW hu), fun i j => h (v i j) ?_⟩
        have hmem : column ⟨i, j⟩ ∈ Submodule.span k (Set.range column) :=
          Submodule.subset_span ⟨⟨i, j⟩, rfl⟩
        exact (show Submodule.span k (Set.range column) ≤ W from le_sup_right) hmem
      · rintro ⟨hU, hv⟩
        have hker : W ≤ LinearMap.ker (B x) := by
          change U ⊔ Submodule.span k (Set.range column) ≤ LinearMap.ker (B x)
          refine sup_le ?_ (Submodule.span_le.mpr ?_)
          · intro u hu
            exact LinearMap.mem_ker.mpr (hU u hu)
          · rintro _ ⟨j, rfl⟩
            exact LinearMap.mem_ker.mpr (hv j.1 j.2)
        intro w hw
        exact LinearMap.mem_ker.mp (hker hw)
    constructor
    · intro hW x hU hv
      have h := (hann x).mpr ⟨hU, hv⟩
      rw [hW, Submodule.dualAnnihilator_top] at h
      exact B.injective (((Submodule.mem_bot k).mp h).trans (map_zero B).symm)
    · intro h
      apply (Submodule.dualAnnihilator_eq_bot_iff (W := W)).mp
      refine eq_bot_iff.mpr ?_
      intro f hf
      obtain ⟨x, rfl⟩ := B.surjective f
      obtain ⟨hU, hv⟩ := (hann x).mp hf
      exact (Submodule.mem_bot k).mpr (by rw [h x hU hv, map_zero])
  · let projected : (Σ i, Fin (r i)) → (V ⧸ U) := U.mkQ ∘ column
    have hall : W.map U.mkQ = Submodule.span k (Set.range projected) := by
      change (U ⊔ Submodule.span k (Set.range column)).map U.mkQ =
        Submodule.span k (Set.range (U.mkQ ∘ column))
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span,
        Set.range_comp U.mkQ column]
    obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k projected
    let : Finite κ := hli.finite
    let : Fintype κ := Fintype.ofFinite κ
    let s := (Finset.univ : Finset κ).map (⟨a, ha⟩ : κ ↪ (Σ i, Fin (r i)))
    have hs : (s : Set (Σ i, Fin (r i))) = Set.range a := by
      simp only [s, Finset.coe_map, Finset.coe_univ, Set.image_univ, Function.Embedding.coeFn_mk]
    have hker : LinearMap.ker (Submodule.factor hUW) = W.map U.mkQ := by
      simp only [Submodule.factor, Submodule.ker_mapQ, Submodule.comap_id]
    have hsum : Module.finrank k (V ⧸ W) + Module.finrank k (W.map U.mkQ) =
        Module.finrank k (V ⧸ U) := by
      have h := (Submodule.factor hUW).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective hUW), finrank_top, hker] at h
      exact h
    refine ⟨s, ?_, ?_⟩
    · calc
        s.card = Fintype.card κ := by simp only [s, Finset.card_map, Finset.card_univ]
        _ = Module.finrank k (Submodule.span k (Set.range (projected ∘ a))) :=
          (finrank_span_eq_card hli).symm
        _ = Module.finrank k (W.map U.mkQ) := by rw [hspan, ← hall]
        _ = Module.finrank k (V ⧸ U) - Module.finrank k (V ⧸ W) := by
          rw [← hsum, Nat.add_sub_cancel_left]
    · have hsel : (Submodule.span k (column '' (s : Set (Σ i, Fin (r i))))).map U.mkQ =
          Submodule.span k (Set.range (projected ∘ a)) := by
        rw [Submodule.map_span, hs, Set.image_image]
        change Submodule.span k (projected '' Set.range a) =
          Submodule.span k (Set.range (projected ∘ a))
        exact congrArg (Submodule.span k) (Set.range_comp projected a).symm
      have hm := hall.trans (hspan.symm.trans hsel.symm)
      simpa only [Submodule.comap_map_mkQ, sup_eq_right.mpr hUW] using
        congrArg (Submodule.comap U.mkQ) hm
