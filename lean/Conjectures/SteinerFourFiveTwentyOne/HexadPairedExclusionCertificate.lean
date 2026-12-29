import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.HexadPairedExclusionCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x y z w u v : Fin 21, x ≠ y → x ≠ z → x ≠ w → x ≠ u → x ≠ v → y ≠ z → y ≠ w → y ≠ u → y ≠ v → z ≠ w → z ≠ u → z ≠ v → w ≠ u → w ≠ v → u ≠ v → (((P.filter fun B => {z, w, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B).image fun B => B \ {z, w, u, v}).card = (P.filter fun B => {z, w, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, w, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B).image fun B => B \ {z, w, u, v}), B.card = 1 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B ∧ v ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, w, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B).image fun B => B \ {z, w, u, v}), ∀ C ∈ ((P.filter fun B => {z, w, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B).image fun B => B \ {z, w, u, v}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {z, w, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ v ∉ B).image fun B => B \ {z, w, u}).card = (P.filter fun B => {z, w, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ v ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, w, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ v ∉ B).image fun B => B \ {z, w, u}), B.card = 2 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B ∧ v ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, w, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ v ∉ B).image fun B => B \ {z, w, u}), ∀ C ∈ ((P.filter fun B => {z, w, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ v ∉ B).image fun B => B \ {z, w, u}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {z, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B).image fun B => B \ {z, u, v}).card = (P.filter fun B => {z, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B).image fun B => B \ {z, u, v}), B.card = 2 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B ∧ v ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B).image fun B => B \ {z, u, v}), ∀ C ∈ ((P.filter fun B => {z, u, v} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B).image fun B => B \ {z, u, v}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {z, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {z, u}).card = (P.filter fun B => {z, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B ∧ v ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {z, u}), B.card = 3 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B ∧ v ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {z, u}), ∀ C ∈ ((P.filter fun B => {z, u} ⊆ B ∧ x ∉ B ∧ y ∉ B ∧ w ∉ B ∧ v ∉ B).image fun B => B \ {z, u}), B ≠ C → (B ∩ C).card ≤ 1)))) := by
  intro P hsize hinter
  have uniq : ∀ Q : Finset (Fin 21), Q.card = 4 → ∀ B ∈ P, Q ⊆ B → ∀ C ∈ P, Q ⊆ C → B = C := by
    intro Q hQ B hB hQB C hC hQC
    by_contra h
    have h₁ := Finset.card_le_card (Finset.subset_inter hQB hQC)
    have h₂ := hinter B hB C hC h
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hd : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint (B.powersetCard 4) (C.powersetCard 4) := by
      intro B hB C hC hne
      rw [Finset.disjoint_left]
      intro Q hQB hQC
      obtain ⟨sB, hQ⟩ := Finset.mem_powersetCard.mp hQB
      obtain ⟨sC, _⟩ := Finset.mem_powersetCard.mp hQC
      exact hne (uniq Q hQ B hB sB C hC sC)
    have hs : P.biUnion (fun B => B.powersetCard 4) ⊆ (Finset.univ : Finset (Fin 21)).powersetCard 4 := by
      intro Q hQ
      obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hQ
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hB).2⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_biUnion] at hc
    · have he : (∑ B ∈ P, (B.powersetCard 4).card) = ∑ _B ∈ P, 5 := by
        apply Finset.sum_congr rfl
        intro B hB
        rw [Finset.card_powersetCard, hsize B hB]
        decide
      rw [he, Finset.card_powersetCard] at hc
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hc
      have hn : Nat.choose 21 4 = 5985 := by decide
      omega
    · intro B hB C hC hne
      exact hd B hB C hC hne
  · intro Q hQ
    rw [Finset.card_le_one]
    intro B hB C hC
    obtain ⟨hB, sB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hC, sC⟩ := Finset.mem_filter.mp hC
    exact uniq Q hQ B hB sB C hC sC
  · intro x y z w u v hxy hxz hxw hxu hxv hyz hyw hyu hyv hzw hzu hzv hwu hwv huv
    have aux (T : Finset (Fin 21)) (S : Finset (Finset (Fin 21))) (n k : ℕ)
        (ht : 5 - T.card = n) (hk : 3 - T.card = k)
        (hs : ∀ B ∈ S, B ∈ P ∧ T ⊆ B ∧ x ∉ B \ T ∧ y ∉ B \ T ∧ z ∉ B \ T ∧ w ∉ B \ T ∧ u ∉ B \ T ∧ v ∉ B \ T) :
        (S.image fun B => B \ T).card = S.card ∧
        (∀ B ∈ (S.image fun B => B \ T), B.card = n ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B ∧ v ∉ B) ∧
        (∀ B ∈ (S.image fun B => B \ T), ∀ C ∈ (S.image fun B => B \ T), B ≠ C → (B ∩ C).card ≤ k) := by
      refine ⟨Finset.card_image_iff.mpr ?_, ?_, ?_⟩
      · intro B hB C hC he
        change B \ T = C \ T at he
        have sB := (hs B hB).2.1
        have sC := (hs C hC).2.1
        calc
          B = B \ T ∪ T := (Finset.sdiff_union_of_subset sB).symm
          _ = C \ T ∪ T := by rw [he]
          _ = C := Finset.sdiff_union_of_subset sC
      · intro B hB
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨ha, sa, rest⟩ := hs A hA
        refine ⟨?_, rest⟩
        rw [Finset.card_sdiff_of_subset sa, hsize A ha, ht]
      · intro B hB C hC hne
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨ha, sa, _⟩ := hs A hA
        obtain ⟨hd, sd, _⟩ := hs D hD
        have had : A ≠ D := fun e => hne (congrArg (fun R => R \ T) e)
        have hi := hinter A ha D hd had
        have he : (A \ T) ∩ (D \ T) = (A ∩ D) \ T := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          tauto
        rw [he, Finset.card_sdiff_of_subset (Finset.subset_inter sa sd)]
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply aux
      · simp [hzw, hzu, hzv, hwu, hwv, huv]
      · simp [hzw, hzu, hzv, hwu, hwv, huv]
      · intro B hB
        obtain ⟨hb, st, ax, ay⟩ := Finset.mem_filter.mp hB
        exact ⟨hb, st, by simp [ax, ay]⟩
    · apply aux
      · simp [hzw, hzu, hwu]
      · simp [hzw, hzu, hwu]
      · intro B hB
        obtain ⟨hb, st, ax, ay, av⟩ := Finset.mem_filter.mp hB
        exact ⟨hb, st, by simp [ax, ay, av]⟩
    · apply aux
      · simp [hzu, hzv, huv]
      · simp [hzu, hzv, huv]
      · intro B hB
        obtain ⟨hb, st, ax, ay, aw⟩ := Finset.mem_filter.mp hB
        exact ⟨hb, st, by simp [ax, ay, aw]⟩
    · apply aux
      · simp [hzu]
      · simp [hzu]
      · intro B hB
        obtain ⟨hb, st, ax, ay, aw, av⟩ := Finset.mem_filter.mp hB
        exact ⟨hb, st, by simp [ax, ay, aw, av]⟩
