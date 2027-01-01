import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem Conjectures.SteinerFourFiveTwentyOne.LinkClosedEven : (by
    classical
    exact
      ∀ S : Finset (Fin 21), ∀ H : Finset (Finset (Fin 21)), (∀ e ∈ H, e.card = 2) →
      (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) → H.biUnion id = S → S.card = 2 * H.card) := by
  classical
  intro S H hCard hDisjoint hUnion
  have hPair : (H : Set (Finset (Fin 21))).PairwiseDisjoint id := by
    intro e he f hf hef
    exact hDisjoint e (Finset.mem_coe.mp he) f (Finset.mem_coe.mp hf) hef
  calc
    S.card = (H.biUnion id).card := congrArg Finset.card hUnion.symm
    _ = H.sum Finset.card := Finset.card_biUnion hPair
    _ = H.card * 2 := Finset.sum_const_nat hCard
    _ = 2 * H.card := Nat.mul_comm _ _
