import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.NamedQuintupleCrossAnchorCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x y z w u : Fin 21, x ≠ y → x ≠ z → x ≠ w → x ≠ u → y ≠ z → y ≠ w → y ≠ u → z ≠ w → z ≠ u → w ≠ u → (((P.filter fun B => {y, z, w, u} ⊆ B ∧ x ∉ B).image fun B => B \ {y, z, w, u}).card = (P.filter fun B => {y, z, w, u} ⊆ B ∧ x ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {y, z, w, u} ⊆ B ∧ x ∉ B).image fun B => B \ {y, z, w, u}), B.card = 1 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {y, z, w, u} ⊆ B ∧ x ∉ B).image fun B => B \ {y, z, w, u}), ∀ C ∈ ((P.filter fun B => {y, z, w, u} ⊆ B ∧ x ∉ B).image fun B => B \ {y, z, w, u}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {y, z, u} ⊆ B ∧ x ∉ B ∧ w ∉ B).image fun B => B \ {y, z, u}).card = (P.filter fun B => {y, z, u} ⊆ B ∧ x ∉ B ∧ w ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {y, z, u} ⊆ B ∧ x ∉ B ∧ w ∉ B).image fun B => B \ {y, z, u}), B.card = 2 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {y, z, u} ⊆ B ∧ x ∉ B ∧ w ∉ B).image fun B => B \ {y, z, u}), ∀ C ∈ ((P.filter fun B => {y, z, u} ⊆ B ∧ x ∉ B ∧ w ∉ B).image fun B => B \ {y, z, u}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {y, w, u} ⊆ B ∧ x ∉ B ∧ z ∉ B).image fun B => B \ {y, w, u}).card = (P.filter fun B => {y, w, u} ⊆ B ∧ x ∉ B ∧ z ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {y, w, u} ⊆ B ∧ x ∉ B ∧ z ∉ B).image fun B => B \ {y, w, u}), B.card = 2 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {y, w, u} ⊆ B ∧ x ∉ B ∧ z ∉ B).image fun B => B \ {y, w, u}), ∀ C ∈ ((P.filter fun B => {y, w, u} ⊆ B ∧ x ∉ B ∧ z ∉ B).image fun B => B \ {y, w, u}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {y, u} ⊆ B ∧ x ∉ B ∧ z ∉ B ∧ w ∉ B).image fun B => B \ {y, u}).card = (P.filter fun B => {y, u} ⊆ B ∧ x ∉ B ∧ z ∉ B ∧ w ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {y, u} ⊆ B ∧ x ∉ B ∧ z ∉ B ∧ w ∉ B).image fun B => B \ {y, u}), B.card = 3 ∧ x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {y, u} ⊆ B ∧ x ∉ B ∧ z ∉ B ∧ w ∉ B).image fun B => B \ {y, u}), ∀ C ∈ ((P.filter fun B => {y, u} ⊆ B ∧ x ∉ B ∧ z ∉ B ∧ w ∉ B).image fun B => B \ {y, u}), B ≠ C → (B ∩ C).card ≤ 1)))) := by
  intro P hs hi
  have unique : ∀ Q : Finset (Fin 21), Q.card = 4 →
      (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hQ
    apply Finset.card_le_one.mpr
    intro B hB C hC
    obtain ⟨b, qb⟩ := Finset.mem_filter.mp hB
    obtain ⟨c, qc⟩ := Finset.mem_filter.mp hC
    by_contra h
    have := Finset.card_le_card (Finset.subset_inter qb qc)
    have := hi B b C c h
    omega
  refine ⟨?_, unique, ?_⟩
  · have hd : ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
        Disjoint (B.powersetCard 4) (C.powersetCard 4) := by
      intro B b C c h
      apply Finset.disjoint_left.mpr
      intro Q qb qc
      obtain ⟨sb, eq⟩ := Finset.mem_powersetCard.mp qb
      obtain ⟨sc, _⟩ := Finset.mem_powersetCard.mp qc
      have := Finset.card_le_card (Finset.subset_inter sb sc)
      have := hi B b C c h
      omega
    have sub : (P.biUnion fun B => B.powersetCard 4) ⊆
        (Finset.univ : Finset (Fin 21)).powersetCard 4 := by
      intro Q hQ
      obtain ⟨B, _, hb⟩ := Finset.mem_biUnion.mp hQ
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hb).2⟩
    have bound := Finset.card_le_card sub
    rw [Finset.card_biUnion (by
      intro B b C c h
      exact hd B b C c h), Finset.card_powersetCard] at bound
    have he : (∑ B ∈ P, (B.powersetCard 4).card) = ∑ _B ∈ P, 5 := by
      apply Finset.sum_congr rfl
      intro B b
      rw [Finset.card_powersetCard, hs B b]
      decide
    rw [he] at bound
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at bound
    have hn : Nat.choose 21 4 = 5985 := by decide
    rw [hn] at bound
    omega
  · intro x y z w u hxy hxz hxw hxu hyz hyw hyu hzw hzu hwu
    have aux (A : Finset (Fin 21)) (S : Finset (Finset (Fin 21)))
        (n m : ℕ) (hn : 5 - A.card = n) (hm : 3 - A.card ≤ m)
        (hS : ∀ B ∈ S, B ∈ P ∧ A ⊆ B ∧
          x ∉ B \ A ∧ y ∉ B \ A ∧ z ∉ B \ A ∧ w ∉ B \ A ∧ u ∉ B \ A) :
        (S.image fun B => B \ A).card = S.card ∧
        (∀ B ∈ (S.image fun B => B \ A), B.card = n ∧
          x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ w ∉ B ∧ u ∉ B) ∧
        (∀ B ∈ (S.image fun B => B \ A), ∀ C ∈ (S.image fun B => B \ A),
          B ≠ C → (B ∩ C).card ≤ m) := by
      refine ⟨Finset.card_image_iff.mpr ?_, ?_, ?_⟩
      · intro B b C c e
        have sb := (hS B b).2.1
        have sc := (hS C c).2.1
        change B \ A = C \ A at e
        calc
          B = B \ A ∪ A := (Finset.sdiff_union_of_subset sb).symm
          _ = C \ A ∪ A := by rw [e]
          _ = C := Finset.sdiff_union_of_subset sc
      · intro D d
        obtain ⟨B, b, rfl⟩ := Finset.mem_image.mp d
        obtain ⟨bp, ab, rest⟩ := hS B b
        refine ⟨?_, rest⟩
        rw [Finset.card_sdiff_of_subset ab, hs B bp, hn]
      · intro D d E e ne
        obtain ⟨B, b, rfl⟩ := Finset.mem_image.mp d
        obtain ⟨C, c, rfl⟩ := Finset.mem_image.mp e
        obtain ⟨bp, ab, _⟩ := hS B b
        obtain ⟨cp, ac, _⟩ := hS C c
        have bc : B ≠ C := fun h => ne (congrArg (fun T => T \ A) h)
        have bound := hi B bp C cp bc
        have eq : (B \ A) ∩ (C \ A) = (B ∩ C) \ A := by
          ext t
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          tauto
        rw [eq, Finset.card_sdiff_of_subset (Finset.subset_inter ab ac)]
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      apply aux
      · simp [hyz, hyw, hyu, hzw, hzu, hwu]
      · simp [hyz, hyw, hyu, hzw, hzu, hwu]
      · intro B b
        simp only [Finset.mem_filter] at b
        refine ⟨b.1, b.2.1, ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
