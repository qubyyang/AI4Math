import Mathlib.Data.Finset.Card

theorem Conjectures.SteinerFourFiveTwentyOne.LinkOutsideDichotomy : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), (∀ B ∈ D, B.card = 5) →
      (∀ Q : Finset (Fin 21), Q.card = 4 → ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B) →
      ∀ B ∈ D, ∀ P ⊆ B, P.card = 2 → ∀ e : Finset (Fin 21), e.card = 2 → Disjoint e B →
      ∀ C ∈ D, P ∪ e ⊆ C → C ∩ B = P ∨ ((C ∩ B).card = 3 ∧ C \ B = e)) := by
  classical
  intro D hD _hUnique B _hB P hPB hP e he hDisjoint C hC hUnion
  obtain ⟨hPC, heC⟩ := Finset.union_subset_iff.mp hUnion
  have hPsub : P ⊆ C ∩ B := Finset.subset_inter hPC hPB
  have hesub : e ⊆ C \ B := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨heC hx, Finset.disjoint_left.mp hDisjoint hx⟩
  have hPbound := Finset.card_le_card hPsub
  have hebound := Finset.card_le_card hesub
  have hsum : (C \ B).card + (C ∩ B).card = 5 := by
    simpa only [Finset.sdiff_inter_self_left, hD C hC] using
      Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : C ∩ B ⊆ C)
  by_cases h : (C ∩ B).card = 2
  · exact Or.inl (Finset.eq_of_subset_of_card_le hPsub (by omega)).symm
  · exact Or.inr ⟨by omega, (Finset.eq_of_subset_of_card_le hesub (by omega)).symm⟩
