import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PairCount51 : (by
    classical
    exact
      ∀ A B C : Finset (Fin 21), A.card = 7 → B.card = 6 → C.card = 6 →
        Disjoint A B → Disjoint A C → Disjoint B C →
        (A.powersetCard 2 ∪ B.powersetCard 2 ∪ C.powersetCard 2).card = 51) := by
  classical
  intro A B C hA hB hC hAB hAC hBC
  have pairs {S T : Finset (Fin 21)} (h : Disjoint S T) :
      Disjoint (S.powersetCard 2) (T.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro P hS hT
    obtain ⟨hs, hp⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < P.card by rw [hp]; decide)
    exact Finset.disjoint_left.mp h (hs hx) ((Finset.mem_powersetCard.mp hT).1 hx)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨pairs hAC, pairs hBC⟩),
      Finset.card_union_of_disjoint (pairs hAB),
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      hA, hB, hC]
  decide
