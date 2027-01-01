import Mathlib.Data.Finset.Card

theorem Conjectures.SteinerFourFiveTwentyOne.LinkThirdTriple : (by
    classical
    exact
      ∀ B T U : Finset (Fin 21), B.card = 5 → T ⊆ B → U ⊆ B → T.card = 3 → U.card = 3 → (T ∩ U).card = 2 →
      let V := (T ∩ U) ∪ (B \ (T ∪ U))
      V ⊆ B ∧ V.card = 3 ∧ T ∩ V = T ∩ U ∧ U ∩ V = T ∩ U) := by
  classical
  intro B T U hB hTB hUB hT hU hInter
  have hUnion : (T ∪ U).card = 4 := by
    rw [Finset.card_union, hT, hU, hInter]
  have hRest : (B \ (T ∪ U)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hTB hUB), hB, hUnion]
  have hDisjoint : Disjoint (T ∩ U) (B \ (T ∪ U)) := by
    rw [Finset.disjoint_left]
    intro x hx hxRest
    exact (Finset.mem_sdiff.mp hxRest).2
      (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hx).1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxInter | hxRest
    · exact hTB (Finset.mem_inter.mp hxInter).1
    · exact (Finset.mem_sdiff.mp hxRest).1
  · rw [Finset.card_union_of_disjoint hDisjoint, hInter, hRest]
  · apply Finset.ext
    intro x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      rcases hx.2 with hxInter | hxRest
      · exact hxInter
      · exact False.elim (hxRest.2 (Or.inl hx.1))
    · intro hx
      exact ⟨hx.1, Or.inl hx⟩
  · apply Finset.ext
    intro x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      rcases hx.2 with hxInter | hxRest
      · exact hxInter
      · exact False.elim (hxRest.2 (Or.inr hx.1))
    · intro hx
      exact ⟨hx.2, Or.inl hx⟩
