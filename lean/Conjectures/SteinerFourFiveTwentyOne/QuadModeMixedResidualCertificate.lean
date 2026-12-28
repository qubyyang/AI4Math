import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.QuadModeMixedResidualCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ Q T : Finset (Fin 21), Q.card = 1 → T.card = 5 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 4 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 2) ∧ (Q ∪ T).card = 6) ∧ (∀ Q T : Finset (Fin 21), Q.card = 2 → T.card = 7 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 3 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 1) ∧ (Q ∪ T).card = 9) ∧ (∀ Q T : Finset (Fin 21), Q.card = 3 → T.card = 11 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 2 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 14) ∧ (∀ Q T : Finset (Fin 21), Q.card = 4 → T.card = 13 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 1 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 17)) := by
  intro P hP hI
  have hu : ∀ Q : Finset (Fin 21), Q.card = 4 → ∀ B ∈ P, ∀ C ∈ P, Q ⊆ B → Q ⊆ C → B = C := by
    intro Q hQ B hB C hC hQB hQC
    by_contra hn
    have h := Finset.card_le_card (Finset.subset_inter hQB hQC)
    have := hI B hB C hC hn
    omega
  constructor
  · let f := fun B : Finset (Fin 21) => B.powersetCard 4
    have hd : (↑P : Set (Finset (Fin 21))).PairwiseDisjoint f := by
      intro B hB C hC hn
      apply Finset.disjoint_left.mpr
      intro Q hQB hQC
      obtain ⟨hb, hq⟩ := Finset.mem_powersetCard.mp hQB
      obtain ⟨hc, _⟩ := Finset.mem_powersetCard.mp hQC
      exact hn (hu Q hq B hB C hC hb hc)
    have hs : P.biUnion f ⊆ (Finset.univ : Finset (Fin 21)).powersetCard 4 := by
      intro Q hQ
      obtain ⟨B, _, hb⟩ := Finset.mem_biUnion.mp hQ
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hb).2⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_biUnion hd, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
    have he : (∑ B ∈ P, (f B).card) = ∑ _B ∈ P, 5 := by
      apply Finset.sum_congr rfl
      intro B hB
      change (B.powersetCard 4).card = 5
      rw [Finset.card_powersetCard, hP B hB]
      decide
    rw [he, Finset.sum_const, smul_eq_mul] at h
    have hc : Nat.choose 21 4 = 5985 := by decide
    rw [hc] at h
    omega
  constructor
  · intro Q hQ
    apply Finset.card_le_one.mpr
    intro B hB C hC
    obtain ⟨hb, hqb⟩ := Finset.mem_filter.mp hB
    obtain ⟨hc, hqc⟩ := Finset.mem_filter.mp hC
    exact hu Q hQ B hb C hc hqb hqc
  have aux (Q T : Finset (Fin 21)) (hd : Disjoint Q T) :
      let F := P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B
      let R := F.image fun B => B \ Q
      R.card = F.card ∧
      (∀ B ∈ R, B.card = 5 - Q.card ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧
      (∀ B ∈ R, ∀ C ∈ R, B ≠ C → (B ∩ C).card ≤ 3 - Q.card) ∧
      (Q ∪ T).card = Q.card + T.card := by
    intro F R
    refine ⟨Finset.card_image_iff.mpr ?_, ?_, ?_, Finset.card_union_of_disjoint hd⟩
    · intro B hB C hC he
      have hb := (Finset.mem_filter.mp (show B ∈ F from hB)).2.1
      have hc := (Finset.mem_filter.mp (show C ∈ F from hC)).2.1
      change B \ Q = C \ Q at he
      calc
        B = B \ Q ∪ Q := (Finset.sdiff_union_of_subset hb).symm
        _ = C \ Q ∪ Q := by rw [he]
        _ = C := Finset.sdiff_union_of_subset hc
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨ha, hqa, ht⟩ := Finset.mem_filter.mp hA
      constructor
      · rw [Finset.card_sdiff_of_subset hqa, hP A ha]
      · intro z hz hzB
        obtain ⟨hza, hzn⟩ := Finset.mem_sdiff.mp hzB
        rcases Finset.mem_union.mp hz with hz | hz
        · exact hzn hz
        · exact ht z hz hza
    · intro B hB C hC hn
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨ha, hqa, _⟩ := Finset.mem_filter.mp hA
      obtain ⟨hd', hqd, _⟩ := Finset.mem_filter.mp hD
      have had : A ≠ D := fun e => hn (congrArg (fun X => X \ Q) e)
      have he : (A \ Q) ∩ (D \ Q) = (A ∩ D) \ Q := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [he, Finset.card_sdiff_of_subset (Finset.subset_inter hqa hqd)]
      exact Nat.sub_le_sub_right (hI A ha D hd' had) _
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro Q T hQ hT hd
    simpa only [hQ, hT] using aux Q T hd
