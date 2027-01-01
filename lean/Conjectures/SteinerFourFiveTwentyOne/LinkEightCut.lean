import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

theorem Conjectures.SteinerFourFiveTwentyOne.LinkEightCut : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      X.card = 16 → (∀ e ∈ E, e ⊆ X) → ∀ S T, closed S → closed T → S.card = 4 → T.card = 4 → Disjoint S T →
      closed (S ∪ T) ∧ closed (X \ (S ∪ T)) ∧ (X \ (S ∪ T)).card = 8) := by
  classical
  intro X E closed hX hE S T hS hT hSc hTc hST
  change S ⊆ X ∧ (∀ e ∈ E, e ⊆ S ∨ Disjoint e S) at hS
  change T ⊆ X ∧ (∀ e ∈ E, e ⊆ T ∨ Disjoint e T) at hT
  have hUnion : S ∪ T ⊆ X := Finset.union_subset hS.1 hT.1
  have hEdges : ∀ e ∈ E, e ⊆ S ∪ T ∨ Disjoint e (S ∪ T) := by
    intro e he
    rcases hS.2 e he with hs | hs
    · exact Or.inl (Finset.Subset.trans hs Finset.subset_union_left)
    · rcases hT.2 e he with ht | ht
      · exact Or.inl (Finset.Subset.trans ht Finset.subset_union_right)
      · exact Or.inr (Finset.disjoint_union_right.mpr ⟨hs, ht⟩)
  refine ⟨⟨hUnion, hEdges⟩, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
  · intro e he
    rcases hEdges e he with h | h
    · exact Or.inr (Finset.disjoint_of_subset_left h Finset.disjoint_sdiff)
    · refine Or.inl ?_
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hE e he ha, Finset.disjoint_left.mp h ha⟩
  · rw [Finset.card_sdiff_of_subset hUnion, Finset.card_union_eq_card_add_card.mpr hST,
      hX, hSc, hTc]
