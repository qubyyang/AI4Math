import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

theorem Conjectures.SteinerFourFiveTwentyOne.LinkInsideTriples : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), (∀ B ∈ D, B.card = 5) →
      (∀ Q : Finset (Fin 21), Q.card = 4 → ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B) →
      ∀ B ∈ D, ∀ P ⊆ B, P.card = 2 →
      let X := (Finset.univ : Finset (Fin 21)) \ B
      let R := (D.filter (fun C => C ∩ B = P)).image (fun C => C \ B)
      R ⊆ X.powersetCard 3) := by
  classical
  intro D hD _hUnique B _hB P _hPB hP
  change
    (D.filter (fun C => C ∩ B = P)).image (fun C => C \ B) ⊆
      ((Finset.univ : Finset (Fin 21)) \ B).powersetCard 3
  intro S hS
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hCD, hCB⟩ := Finset.mem_filter.mp hC
  apply Finset.mem_powersetCard.mpr
  refine ⟨Finset.sdiff_subset_sdiff_left B (Finset.subset_univ C), ?_⟩
  have hcard := Finset.card_sdiff_add_card_inter C B
  rw [hCB, hP, hD C hCD] at hcard
  exact Nat.add_right_cancel (show (C \ B).card + 2 = 3 + 2 from hcard)
