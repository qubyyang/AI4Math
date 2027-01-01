import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Lattice.Basic

theorem Conjectures.SteinerFourFiveTwentyOne.LinkClosedInter : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ E : Finset (Finset (Fin 21)),
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      ∀ S T, closed S → closed T → closed (S ∩ T)) := by
  classical
  intro X E
  dsimp only
  intro S T hS hT
  refine ⟨?_, ?_⟩
  · intro a ha
    exact hS.1 (Finset.mem_of_mem_inter_left ha)
  · intro e he
    rcases hS.2 e he with heS | hdS
    · rcases hT.2 e he with heT | hdT
      · exact Or.inl (Finset.subset_inter heS heT)
      · exact Or.inr (Finset.disjoint_of_subset_right Finset.inter_subset_right hdT)
    · exact Or.inr (Finset.disjoint_of_subset_right Finset.inter_subset_left hdS)
