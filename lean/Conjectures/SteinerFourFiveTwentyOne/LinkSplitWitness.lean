import Mathlib.Data.Finset.Card

theorem Conjectures.SteinerFourFiveTwentyOne.LinkSplitWitness : (by
    classical
    exact
      ∀ B T U : Finset (Fin 21), T ⊆ B → U ⊆ B → T.card = 3 → U.card = 3 → (T ∩ U).card = 2 →
      let P := T ∩ U
      ∃ x ∈ B \ P, ∃ y ∈ B \ P, x ≠ y ∧ T = insert x P ∧ U = insert y P) := by
  classical
  intro B T U hTB hUB hT hU hInter
  let P := T ∩ U
  change ∃ x ∈ B \ P, ∃ y ∈ B \ P, x ≠ y ∧ T = insert x P ∧ U = insert y P
  have hP : P.card = 2 := hInter
  have findExtra (S : Finset (Fin 21)) (hPS : P ⊆ S) (hS : S.card = 3) :
      ∃ x ∈ S, x ∉ P ∧ S = insert x P := by
    have hlt : P.card < S.card := by rw [hP, hS] <;> decide
    obtain ⟨x, hx, hxP⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hsub : insert x P ⊆ S := Finset.insert_subset hx hPS
    have hcard : S.card ≤ (insert x P).card := by
      rw [hS, Finset.card_insert_of_notMem hxP, hP] <;> decide
    exact ⟨x, hx, hxP, (Finset.eq_of_subset_of_card_le hsub hcard).symm⟩
  obtain ⟨x, hxT, hxP, hTx⟩ := findExtra T Finset.inter_subset_left hT
  obtain ⟨y, hyU, hyP, hUy⟩ := findExtra U Finset.inter_subset_right hU
  refine ⟨x, Finset.mem_sdiff.mpr ⟨hTB hxT, hxP⟩,
    y, Finset.mem_sdiff.mpr ⟨hUB hyU, hyP⟩, ?_, hTx, hUy⟩
  intro hxy
  exact hxP (Finset.mem_inter.mpr ⟨hxT, hxy.symm ▸ hyU⟩)
