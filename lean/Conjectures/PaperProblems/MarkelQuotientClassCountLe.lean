import Mathlib

theorem Conjectures.PaperProblems.MarkelQuotientClassCountLe : (∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal], Nat.card (ConjClasses (G ⧸ N)) ≤ Nat.card (ConjClasses G)) := by
  intro G _ _ N _
  refine Nat.card_le_card_of_surjective (ConjClasses.map (QuotientGroup.mk' N)) ?_
  rintro ⟨x⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨ConjClasses.mk g, rfl⟩
