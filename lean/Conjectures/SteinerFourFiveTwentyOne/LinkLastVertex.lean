import Mathlib.Data.Finset.Powerset

theorem Conjectures.SteinerFourFiveTwentyOne.LinkLastVertex : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 19 → ∀ D : Finset (Finset (Fin 21)), D ⊆ Y.powersetCard 3 →
      (∀ e ∈ Y.powersetCard 2, ∃! T : Finset (Fin 21), T ∈ D ∧ e ⊆ T) →
      ∀ e ∈ Y.powersetCard 2, ∃! z : Fin 21, z ∈ Y \ e ∧ insert z e ∈ D) := by
  classical
  intro Y _hY D hD hlink e he
  obtain ⟨T, ⟨hTD, heT⟩, hUnique⟩ := hlink e he
  obtain ⟨hTY, hTcard⟩ := Finset.mem_powersetCard.mp (hD hTD)
  have hecard := (Finset.mem_powersetCard.mp he).2
  have hlt : e.card < T.card := by
    rw [hecard, hTcard] <;> decide
  obtain ⟨z, hzT, hze⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hzEq : insert z e = T := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hzT, heT⟩)
    rw [hTcard, Finset.card_insert_of_notMem hze, hecard] <;> decide
  refine ⟨z, ⟨Finset.mem_sdiff.mpr ⟨hTY hzT, hze⟩, ?_⟩, ?_⟩
  · rw [hzEq]
    exact hTD
  · intro w hw
    have hwEq : insert w e = T :=
      hUnique (insert w e) ⟨hw.2, Finset.subset_insert w e⟩
    have hwInsert : w ∈ insert z e := by
      rw [hzEq, ← hwEq]
      exact Finset.mem_insert_self w e
    exact (Finset.mem_insert.mp hwInsert).resolve_right (Finset.mem_sdiff.mp hw.1).2
