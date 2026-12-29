import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.HeptadecadMapleResidualCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x y z w u v s r t q p o d c b e g : Fin 21, x ≠ y → x ≠ z → x ≠ w → x ≠ u → x ≠ v → x ≠ s → x ≠ r → x ≠ t → x ≠ q → x ≠ p → x ≠ o → x ≠ d → x ≠ c → x ≠ b → x ≠ e → x ≠ g → y ≠ z → y ≠ w → y ≠ u → y ≠ v → y ≠ s → y ≠ r → y ≠ t → y ≠ q → y ≠ p → y ≠ o → y ≠ d → y ≠ c → y ≠ b → y ≠ e → y ≠ g → z ≠ w → z ≠ u → z ≠ v → z ≠ s → z ≠ r → z ≠ t → z ≠ q → z ≠ p → z ≠ o → z ≠ d → z ≠ c → z ≠ b → z ≠ e → z ≠ g → w ≠ u → w ≠ v → w ≠ s → w ≠ r → w ≠ t → w ≠ q → w ≠ p → w ≠ o → w ≠ d → w ≠ c → w ≠ b → w ≠ e → w ≠ g → u ≠ v → u ≠ s → u ≠ r → u ≠ t → u ≠ q → u ≠ p → u ≠ o → u ≠ d → u ≠ c → u ≠ b → u ≠ e → u ≠ g → v ≠ s → v ≠ r → v ≠ t → v ≠ q → v ≠ p → v ≠ o → v ≠ d → v ≠ c → v ≠ b → v ≠ e → v ≠ g → s ≠ r → s ≠ t → s ≠ q → s ≠ p → s ≠ o → s ≠ d → s ≠ c → s ≠ b → s ≠ e → s ≠ g → r ≠ t → r ≠ q → r ≠ p → r ≠ o → r ≠ d → r ≠ c → r ≠ b → r ≠ e → r ≠ g → t ≠ q → t ≠ p → t ≠ o → t ≠ d → t ≠ c → t ≠ b → t ≠ e → t ≠ g → q ≠ p → q ≠ o → q ≠ d → q ≠ c → q ≠ b → q ≠ e → q ≠ g → p ≠ o → p ≠ d → p ≠ c → p ≠ b → p ≠ e → p ≠ g → o ≠ d → o ≠ c → o ≠ b → o ≠ e → o ≠ g → d ≠ c → d ≠ b → d ≠ e → d ≠ g → c ≠ b → c ≠ e → c ≠ g → b ≠ e → b ≠ g → e ≠ g → (((P.filter fun B => {z, p} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, p}).card = (P.filter fun B => {z, p} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, p} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, p}), B.card = 3 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, p} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, p}), ∀ C ∈ ((P.filter fun B => {z, p} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, p}), B ≠ C → (B ∩ C).card ≤ 1)) ∧ (((P.filter fun B => {x, u, t, c} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, c}).card = (P.filter fun B => {x, u, t, c} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, b, e, g} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, u, t, c} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, c}), B.card = 1 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x, u, t, c} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, c}), ∀ C ∈ ((P.filter fun B => {x, u, t, c} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, c}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {s} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {s}).card = (P.filter fun B => {s} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {s} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {s}), B.card = 4 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {s} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {s}), ∀ C ∈ ((P.filter fun B => {s} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {s}), B ≠ C → (B ∩ C).card ≤ 2)) ∧ (((P.filter fun B => {y, r, e} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, s, t, q, p, o, d, c, b, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, r, e}).card = (P.filter fun B => {y, r, e} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, s, t, q, p, o, d, c, b, g} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {y, r, e} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, s, t, q, p, o, d, c, b, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, r, e}), B.card = 2 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {y, r, e} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, s, t, q, p, o, d, c, b, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, r, e}), ∀ C ∈ ((P.filter fun B => {y, r, e} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, s, t, q, p, o, d, c, b, g} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, r, e}), B ≠ C → (B ∩ C).card ≤ 0)))) := by
  intro P hsize hinter
  have unique : ∀ Q : Finset (Fin 21), Q.card = 4 →
      (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    apply Finset.card_le_one.mpr
    intro B hB C hC
    obtain ⟨hB, hQB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hC, hQC⟩ := Finset.mem_filter.mp hC
    by_contra h
    have := Finset.card_le_card (Finset.subset_inter hQB hQC)
    have := hinter B hB C hC h
    omega
  refine ⟨?_, unique, ?_⟩
  · have hd : ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
        Disjoint (B.powersetCard 4) (C.powersetCard 4) := by
      intro B hB C hC hne
      apply Finset.disjoint_left.mpr
      intro Q hQB hQC
      obtain ⟨hQB, hQ⟩ := Finset.mem_powersetCard.mp hQB
      obtain ⟨hQC, _⟩ := Finset.mem_powersetCard.mp hQC
      have := Finset.card_le_card (Finset.subset_inter hQB hQC)
      have := hinter B hB C hC hne
      omega
    have hs : P.biUnion (fun B => B.powersetCard 4) ⊆
        (Finset.univ : Finset (Fin 21)).powersetCard 4 := by
      intro Q hQ
      obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hQ
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hB).2⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_biUnion (by
      intro B hB C hC hne
      exact hd B hB C hC hne), Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin] at h
    have he : (∑ B ∈ P, (B.powersetCard 4).card) = P.card * 5 := by
      calc
        _ = ∑ _B ∈ P, (5 : ℕ) := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [Finset.card_powersetCard, hsize B hB]
          decide
        _ = _ := by simp
    rw [he] at h
    have hc : Nat.choose 21 4 = 5985 := by decide
    rw [hc] at h
    omega
  · have residual (A D H : Finset (Fin 21)) (n k : ℕ)
        (ha : 5 - A.card = n) (hk : 3 - A.card ≤ k)
        (hh : H ⊆ A ∪ D) :
        ((P.filter fun B => A ⊆ B ∧ ∀ a ∈ D, a ∉ B).image
          fun B => B \ A).card =
          (P.filter fun B => A ⊆ B ∧ ∀ a ∈ D, a ∉ B).card ∧
        (∀ B ∈ ((P.filter fun B => A ⊆ B ∧ ∀ a ∈ D, a ∉ B).image
          fun B => B \ A), B.card = n ∧ ∀ a ∈ H, a ∉ B) ∧
        (∀ B ∈ ((P.filter fun B => A ⊆ B ∧ ∀ a ∈ D, a ∉ B).image
          fun B => B \ A), ∀ C ∈ ((P.filter fun B => A ⊆ B ∧ ∀ a ∈ D, a ∉ B).image
          fun B => B \ A), B ≠ C → (B ∩ C).card ≤ k) := by
      refine ⟨Finset.card_image_iff.mpr ?_, ?_, ?_⟩
      · intro B hB C hC he
        have hb := (Finset.mem_filter.mp hB).2.1
        have hc := (Finset.mem_filter.mp hC).2.1
        change B \ A = C \ A at he
        calc
          B = B \ A ∪ A := (Finset.sdiff_union_of_subset hb).symm
          _ = C \ A ∪ A := by rw [he]
          _ = C := Finset.sdiff_union_of_subset hc
      · intro B hB
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hT, hAT, hDT⟩ := Finset.mem_filter.mp hT
        refine ⟨?_, ?_⟩
        · rw [Finset.card_sdiff_of_subset hAT, hsize T hT, ha]
        · intro a haH ham
          obtain ⟨hat, han⟩ := Finset.mem_sdiff.mp ham
          rcases Finset.mem_union.mp (hh haH) with h | h
          · exact han h
          · exact hDT a h hat
      · intro B hB C hC hne
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨hT, hAT, _⟩ := Finset.mem_filter.mp hT
        obtain ⟨hU, hAU, _⟩ := Finset.mem_filter.mp hU
        have htu : T ≠ U := fun h => hne (congrArg (fun V => V \ A) h)
        have hi := hinter T hT U hU htu
        have he : (T \ A) ∩ (U \ A) = (T ∩ U) \ A := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          tauto
        rw [he, Finset.card_sdiff_of_subset (Finset.subset_inter hAT hAU)]
        omega
    intro x y z w u v s r t q p o d c b e g
    intros
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      apply residual
      · simp_all only [Finset.card_insert_of_notMem, Finset.card_singleton,
          Finset.mem_insert, Finset.mem_singleton, not_false_eq_true,
          or_self, false_or, or_false] <;> decide
      · simp_all only [Finset.card_insert_of_notMem, Finset.card_singleton,
          Finset.mem_insert, Finset.mem_singleton, not_false_eq_true,
          or_self, false_or, or_false] <;> decide
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          subst a <;> simp
