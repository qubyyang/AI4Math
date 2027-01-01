import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Union

theorem Conjectures.SteinerFourFiveTwentyOne.LinkNoClosedPair : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ M N : Finset (Finset (Fin 21)),
      let perfect := fun H : Finset (Finset (Fin 21)) => (∀ e ∈ H, e.card = 2) ∧
        (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) ∧ H.biUnion id = X
      perfect M → perfect N → Disjoint M N →
      let E := M ∪ N
      let closed := fun S : Finset (Fin 21) => S ⊆ X ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S
      ∀ S, closed S → S.card ≠ 2) := by
  classical
  intro X M N perfect hM hN hMN E closed S hS hCard
  obtain ⟨hSubset, hClosed⟩ := hS
  have hPositive : 0 < S.card := by
    rw [hCard]
    exact Nat.zero_lt_succ 1
  obtain ⟨x, hxS⟩ := Finset.card_pos.mp hPositive
  have hxX : x ∈ X := hSubset hxS
  have mem_of_perfect (H : Finset (Finset (Fin 21))) (hH : perfect H)
      (hHE : H ⊆ E) : S ∈ H := by
    obtain ⟨hSize, _, hCover⟩ := hH
    have hxUnion : x ∈ H.biUnion id := by
      rw [hCover]
      exact hxX
    obtain ⟨e, heH, hxe⟩ := Finset.mem_biUnion.mp hxUnion
    change x ∈ e at hxe
    have heSubset : e ⊆ S := by
      rcases hClosed e (hHE heH) with heSubset | heDisjoint
      · exact heSubset
      · exact (Finset.disjoint_left.mp heDisjoint hxe hxS).elim
    have heEq : e = S :=
      Finset.eq_of_subset_of_card_le heSubset (le_of_eq (hCard.trans (hSize e heH).symm))
    exact heEq ▸ heH
  have hSM : S ∈ M := mem_of_perfect M hM (by
    intro e he
    exact Finset.mem_union_left N he)
  have hSN : S ∈ N := mem_of_perfect N hN (by
    intro e he
    exact Finset.mem_union_right M he)
  exact Finset.disjoint_left.mp hMN hSM hSN
