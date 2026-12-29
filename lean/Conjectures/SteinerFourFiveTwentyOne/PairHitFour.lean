import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.PairHitFour : (by
    classical
    exact
      ∀ A B C Q : Finset (Fin 21), Q ⊆ A ∪ B ∪ C → Q.card = 4 →
        ∃ e ∈ A.powersetCard 2 ∪ B.powersetCard 2 ∪ C.powersetCard 2, e ⊆ Q) := by
  classical
  intro A B C Q hQ hcard
  have cover : Q ⊆ (Q ∩ A) ∪ (Q ∩ B) ∪ (Q ∩ C) := by
    intro x hx
    have h := hQ hx
    simp only [Finset.mem_union, Finset.mem_inter, hx, true_and] at h ⊢
    exact h
  have h₁ := Finset.card_le_card cover
  have h₂ := Finset.card_union_le ((Q ∩ A) ∪ (Q ∩ B)) (Q ∩ C)
  have h₃ := Finset.card_union_le (Q ∩ A) (Q ∩ B)
  have large : 2 ≤ (Q ∩ A).card ∨ 2 ≤ (Q ∩ B).card ∨ 2 ≤ (Q ∩ C).card := by
    omega
  have pair (S : Finset (Fin 21)) (hs : 2 ≤ (Q ∩ S).card) :
      ∃ e ∈ S.powersetCard 2, e ⊆ Q := by
    obtain ⟨e, he, hc⟩ := Finset.exists_subset_card_eq hs
    exact ⟨e, Finset.mem_powersetCard.mpr
      ⟨fun _ hx => (Finset.mem_inter.mp (he hx)).2, hc⟩,
      fun _ hx => (Finset.mem_inter.mp (he hx)).1⟩
  simp only [Finset.mem_union]
  rcases large with ha | hb | hc
  · obtain ⟨e, he, h⟩ := pair A ha
    exact ⟨e, Or.inl (Or.inl he), h⟩
  · obtain ⟨e, he, h⟩ := pair B hb
    exact ⟨e, Or.inl (Or.inr he), h⟩
  · obtain ⟨e, he, h⟩ := pair C hc
    exact ⟨e, Or.inr he, h⟩
