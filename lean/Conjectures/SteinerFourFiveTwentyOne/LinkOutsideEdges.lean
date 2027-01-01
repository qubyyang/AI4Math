import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Fin

theorem Conjectures.SteinerFourFiveTwentyOne.LinkOutsideEdges : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), (∀ B ∈ D, B.card = 5) →
      (∀ Q : Finset (Fin 21), Q.card = 4 → ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B) →
      ∀ B ∈ D, ∀ P ⊆ B, P.card = 2 →
      let X := (Finset.univ : Finset (Fin 21)) \ B
      let H := (D.filter (fun C => P ⊆ C ∧ (C ∩ B).card = 3)).image (fun C => C \ B)
      H ⊆ X.powersetCard 2) := by
  classical
  intro D hSize _ B _ P _ _
  dsimp only
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨C, hC, rfl⟩
  rcases Finset.mem_filter.mp hC with ⟨hCD, _, hInter⟩
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · exact Finset.sdiff_subset_sdiff_left B (Finset.subset_univ C)
  · have hCard := Finset.card_sdiff_add_card_inter C B
    rw [hInter, hSize C hCD] at hCard
    exact Nat.add_right_cancel (show (C \ B).card + 3 = 2 + 3 from hCard)
