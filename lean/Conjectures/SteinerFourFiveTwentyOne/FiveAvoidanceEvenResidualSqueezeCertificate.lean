import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.FiveAvoidanceEvenResidualSqueezeCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ Q T : Finset (Fin 21), Q.card = 0 → T.card = 5 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 5 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 3) ∧ (Q ∪ T).card = 5 ∧ (Q ∪ T)ᶜ.card = 16) ∧ (∀ Q T : Finset (Fin 21), Q.card = 2 → T.card = 5 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 3 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 1) ∧ (Q ∪ T).card = 7 ∧ (Q ∪ T)ᶜ.card = 14) ∧ (∀ Q T : Finset (Fin 21), Q.card = 4 → T.card = 5 → Disjoint Q T → ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q).card = (P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B.card = 1 ∧ ∀ z ∈ Q ∪ T, z ∉ B) ∧ (∀ B ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), ∀ C ∈ ((P.filter fun B => Q ⊆ B ∧ ∀ z ∈ T, z ∉ B).image fun B => B \ Q), B ≠ C → (B ∩ C).card ≤ 0) ∧ (Q ∪ T).card = 9 ∧ (Q ∪ T)ᶜ.card = 12)) := by
  intro P hsize hpack
  have huniq : ∀ Q : Finset (Fin 21), Q.card = 4 →
      (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    apply Finset.card_le_one.mpr
    intro B hB C hC
    obtain ⟨hb, qb⟩ := Finset.mem_filter.mp hB
    obtain ⟨hc, qc⟩ := Finset.mem_filter.mp hC
    by_contra h
    have hl := Finset.card_le_card (Finset.subset_inter qb qc)
    have hu := hpack B hb C hc h
    omega
  refine ⟨?_, huniq, ?_, ?_, ?_⟩
  · let U := (Finset.univ : Finset (Fin 21)).powersetCard 4
    have hu : U.card = 5985 := by
      rw [show U = (Finset.univ : Finset (Fin 21)).powersetCard 4 from rfl,
        Finset.card_powersetCard]
      simp
      <;> decide
    have he : ∑ B ∈ P, (B.powersetCard 4).card =
        ∑ Q ∈ U, (P.filter fun B => Q ⊆ B).card := by
      calc
        _ = ∑ B ∈ P, ∑ Q ∈ U, if Q ⊆ B then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext Q
          simp [U, Finset.mem_powersetCard, and_comm]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro Q hQ
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hl : ∑ B ∈ P, (B.powersetCard 4).card = P.card * 5 := by
      calc
        _ = ∑ _B ∈ P, 5 := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [Finset.card_powersetCard, hsize B hB]
          decide
        _ = _ := by simp
    have hr : (∑ Q ∈ U, (P.filter fun B => Q ⊆ B).card) ≤ ∑ _Q ∈ U, 1 := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact huniq Q (Finset.mem_powersetCard.mp hQ).2
    rw [← he, hl] at hr
    simp [hu] at hr
    omega
  all_goals
    intro Q T hQ hT hd
    have hun := Finset.card_union_of_disjoint hd
    have hco := Finset.card_compl (Q ∪ T)
    simp only [Fintype.card_fin] at hco
    refine ⟨Finset.card_image_of_injOn ?_, ?_, ?_, by omega, by omega⟩
    · intro B hB C hC he
      have qb := (Finset.mem_filter.mp hB).2.1
      have qc := (Finset.mem_filter.mp hC).2.1
      change B \ Q = C \ Q at he
      calc
        B = B \ Q ∪ Q := (Finset.sdiff_union_of_subset qb).symm
        _ = C \ Q ∪ Q := by rw [he]
        _ = C := Finset.sdiff_union_of_subset qc
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨ha, qa, ta⟩ := Finset.mem_filter.mp hA
      constructor
      · rw [Finset.card_sdiff_of_subset qa, hsize A ha, hQ]
      · intro z hz hzB
        obtain ⟨za, zn⟩ := Finset.mem_sdiff.mp hzB
        rcases Finset.mem_union.mp hz with zq | zt
        · exact zn zq
        · exact ta z zt za
    · intro B hB C hC hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨ha, qa, _⟩ := Finset.mem_filter.mp hA
      obtain ⟨hd', qd, _⟩ := Finset.mem_filter.mp hD
      have had : A ≠ D := fun e => hne (congrArg (fun X => X \ Q) e)
      have hp := hpack A ha D hd' had
      have he : (A \ Q) ∩ (D \ Q) = (A ∩ D) \ Q := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [he, Finset.card_sdiff_of_subset (Finset.subset_inter qa qd)]
      omega
