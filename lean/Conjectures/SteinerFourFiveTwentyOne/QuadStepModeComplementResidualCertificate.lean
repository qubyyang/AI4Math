import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.QuadStepModeComplementResidualCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ Q T : Finset (Fin 21), Q.card = 2 → T.card = 5 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 3 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 1) ∧ (Q ∪ T).card = 7) ∧ (∀ Q T : Finset (Fin 21), Q.card = 6 → T.card = 5 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 0 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 11) ∧ (∀ Q T : Finset (Fin 21), Q.card = 10 → T.card = 5 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 0 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 15)) := by
  intro P hP hI
  have hu : ∀ Q : Finset (Fin 21), Q.card = 4 →
      (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    apply Finset.card_le_one.mpr
    intro B hB C hC
    obtain ⟨hB, hQB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hC, hQC⟩ := Finset.mem_filter.mp hC
    by_contra h
    have := Finset.card_le_card (Finset.subset_inter hQB hQC)
    have := hI B hB C hC h
    omega
  refine ⟨?_, hu, ?_, ?_, ?_⟩
  · have hd : ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
        Disjoint (B.powersetCard 4) (C.powersetCard 4) := by
      intro B hB C hC h
      apply Finset.disjoint_left.mpr
      intro Q hQB hQC
      obtain ⟨hQB, hQ⟩ := Finset.mem_powersetCard.mp hQB
      obtain ⟨hQC, _⟩ := Finset.mem_powersetCard.mp hQC
      have := Finset.card_le_card (Finset.subset_inter hQB hQC)
      have := hI B hB C hC h
      omega
    have hs : (P.biUnion fun B => B.powersetCard 4) ⊆
        (Finset.univ : Finset (Fin 21)).powersetCard 4 := by
      intro Q hQ
      obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hQ
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hB).2⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_biUnion, Finset.card_powersetCard] at hc
    · have he : ∑ B ∈ P, (B.powersetCard 4).card = P.card * 5 := by
        calc
          _ = ∑ _B ∈ P, (5 : ℕ) := by
            apply Finset.sum_congr rfl
            intro B hB
            rw [Finset.card_powersetCard, hP B hB]
            decide
          _ = _ := by simp
      rw [he, Finset.card_univ, Fintype.card_fin] at hc
      have hn : Nat.choose 21 4 = 5985 := by decide
      omega
    · exact fun B hB C hC h => hd B hB C hC h
  · intro Q T hQ hT hd
    refine ⟨Finset.card_image_iff.mpr ?_, ?_, ?_, ?_⟩
    · intro B hB C hC he
      have hb := (Finset.mem_filter.mp hB).2.1
      have hc := (Finset.mem_filter.mp hC).2.1
      change B \ Q = C \ Q at he
      rw [← Finset.sdiff_union_of_subset hb, he,
        Finset.sdiff_union_of_subset hc]
    · intro B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hC, hQC, hTC⟩ := Finset.mem_filter.mp hC
      refine ⟨?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hQC, hP C hC, hQ]
      · intro z hz hzC
        obtain ⟨hzC, hn⟩ := Finset.mem_sdiff.mp hzC
        rcases Finset.mem_union.mp hz with hz | hz
        · exact hn hz
        · exact hTC z hz hzC
    · intro B hB C hC hne
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hD, hQD, _⟩ := Finset.mem_filter.mp hD
      obtain ⟨hE, hQE, _⟩ := Finset.mem_filter.mp hE
      have hi := hI D hD E hE (fun h => hne (congrArg (fun X => X \ Q) h))
      have he : (D \ Q) ∩ (E \ Q) = (D ∩ E) \ Q := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [he, Finset.card_sdiff_of_subset (Finset.subset_inter hQD hQE)]
      omega
    · rw [Finset.card_union_of_disjoint hd, hQ, hT]
  · intro Q T hQ hT hd
    have he : (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hB, hQB, _⟩ := Finset.mem_filter.mp hB
      have := Finset.card_le_card hQB
      have := hP B hB
      omega
    simp [he, Finset.card_union_of_disjoint hd, hQ, hT]
  · intro Q T hQ hT hd
    have he : (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hB, hQB, _⟩ := Finset.mem_filter.mp hB
      have := Finset.card_le_card hQB
      have := hP B hB
      omega
    simp [he, Finset.card_union_of_disjoint hd, hQ, hT]
