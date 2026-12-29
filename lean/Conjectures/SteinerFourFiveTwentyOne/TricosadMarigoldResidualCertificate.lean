import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.TricosadMarigoldResidualCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1771 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x y z w u v s r t q p o d c b e g f n m k j aa : Fin 23, x ≠ y → x ≠ z → x ≠ w → x ≠ u → x ≠ v → x ≠ s → x ≠ r → x ≠ t → x ≠ q → x ≠ p → x ≠ o → x ≠ d → x ≠ c → x ≠ b → x ≠ e → x ≠ g → x ≠ f → x ≠ n → x ≠ m → x ≠ k → x ≠ j → x ≠ aa → y ≠ z → y ≠ w → y ≠ u → y ≠ v → y ≠ s → y ≠ r → y ≠ t → y ≠ q → y ≠ p → y ≠ o → y ≠ d → y ≠ c → y ≠ b → y ≠ e → y ≠ g → y ≠ f → y ≠ n → y ≠ m → y ≠ k → y ≠ j → y ≠ aa → z ≠ w → z ≠ u → z ≠ v → z ≠ s → z ≠ r → z ≠ t → z ≠ q → z ≠ p → z ≠ o → z ≠ d → z ≠ c → z ≠ b → z ≠ e → z ≠ g → z ≠ f → z ≠ n → z ≠ m → z ≠ k → z ≠ j → z ≠ aa → w ≠ u → w ≠ v → w ≠ s → w ≠ r → w ≠ t → w ≠ q → w ≠ p → w ≠ o → w ≠ d → w ≠ c → w ≠ b → w ≠ e → w ≠ g → w ≠ f → w ≠ n → w ≠ m → w ≠ k → w ≠ j → w ≠ aa → u ≠ v → u ≠ s → u ≠ r → u ≠ t → u ≠ q → u ≠ p → u ≠ o → u ≠ d → u ≠ c → u ≠ b → u ≠ e → u ≠ g → u ≠ f → u ≠ n → u ≠ m → u ≠ k → u ≠ j → u ≠ aa → v ≠ s → v ≠ r → v ≠ t → v ≠ q → v ≠ p → v ≠ o → v ≠ d → v ≠ c → v ≠ b → v ≠ e → v ≠ g → v ≠ f → v ≠ n → v ≠ m → v ≠ k → v ≠ j → v ≠ aa → s ≠ r → s ≠ t → s ≠ q → s ≠ p → s ≠ o → s ≠ d → s ≠ c → s ≠ b → s ≠ e → s ≠ g → s ≠ f → s ≠ n → s ≠ m → s ≠ k → s ≠ j → s ≠ aa → r ≠ t → r ≠ q → r ≠ p → r ≠ o → r ≠ d → r ≠ c → r ≠ b → r ≠ e → r ≠ g → r ≠ f → r ≠ n → r ≠ m → r ≠ k → r ≠ j → r ≠ aa → t ≠ q → t ≠ p → t ≠ o → t ≠ d → t ≠ c → t ≠ b → t ≠ e → t ≠ g → t ≠ f → t ≠ n → t ≠ m → t ≠ k → t ≠ j → t ≠ aa → q ≠ p → q ≠ o → q ≠ d → q ≠ c → q ≠ b → q ≠ e → q ≠ g → q ≠ f → q ≠ n → q ≠ m → q ≠ k → q ≠ j → q ≠ aa → p ≠ o → p ≠ d → p ≠ c → p ≠ b → p ≠ e → p ≠ g → p ≠ f → p ≠ n → p ≠ m → p ≠ k → p ≠ j → p ≠ aa → o ≠ d → o ≠ c → o ≠ b → o ≠ e → o ≠ g → o ≠ f → o ≠ n → o ≠ m → o ≠ k → o ≠ j → o ≠ aa → d ≠ c → d ≠ b → d ≠ e → d ≠ g → d ≠ f → d ≠ n → d ≠ m → d ≠ k → d ≠ j → d ≠ aa → c ≠ b → c ≠ e → c ≠ g → c ≠ f → c ≠ n → c ≠ m → c ≠ k → c ≠ j → c ≠ aa → b ≠ e → b ≠ g → b ≠ f → b ≠ n → b ≠ m → b ≠ k → b ≠ j → b ≠ aa → e ≠ g → e ≠ f → e ≠ n → e ≠ m → e ≠ k → e ≠ j → e ≠ aa → g ≠ f → g ≠ n → g ≠ m → g ≠ k → g ≠ j → g ≠ aa → f ≠ n → f ≠ m → f ≠ k → f ≠ j → f ≠ aa → n ≠ m → n ≠ k → n ≠ j → n ≠ aa → m ≠ k → m ≠ j → m ≠ aa → k ≠ j → k ≠ aa → j ≠ aa → (((P.filter fun B => {z, r, c, aa} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, t, q, p, o, d, b, e, g, f, n, m, k, j} : Finset (Fin 23)), a ∉ B).image fun B => B \ {z, r, c, aa}).card = (P.filter fun B => {z, r, c, aa} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, t, q, p, o, d, b, e, g, f, n, m, k, j} : Finset (Fin 23)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, r, c, aa} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, t, q, p, o, d, b, e, g, f, n, m, k, j} : Finset (Fin 23)), a ∉ B).image fun B => B \ {z, r, c, aa}), B.card = 1 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, r, c, aa} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, t, q, p, o, d, b, e, g, f, n, m, k, j} : Finset (Fin 23)), a ∉ B).image fun B => B \ {z, r, c, aa}), ∀ C ∈ ((P.filter fun B => {z, r, c, aa} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, t, q, p, o, d, b, e, g, f, n, m, k, j} : Finset (Fin 23)), a ∉ B).image fun B => B \ {z, r, c, aa}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {v, g} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {v, g}).card = (P.filter fun B => {v, g} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {v, g} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {v, g}), B.card = 3 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {v, g} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {v, g}), ∀ C ∈ ((P.filter fun B => {v, g} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {v, g}), B ≠ C → (B ∩ C).card ≤ 1)) ∧ (((P.filter fun B => {x} ⊆ B ∧ ∀ a ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {x}).card = (P.filter fun B => {x} ⊆ B ∧ ∀ a ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x} ⊆ B ∧ ∀ a ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {x}), B.card = 4 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x} ⊆ B ∧ ∀ a ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {x}), ∀ C ∈ ((P.filter fun B => {x} ⊆ B ∧ ∀ a ∈ ({y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {x}), B ≠ C → (B ∩ C).card ≤ 2)) ∧ (((P.filter fun B => {q, b, k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, p, o, d, c, e, g, f, n, m, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {q, b, k}).card = (P.filter fun B => {q, b, k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, p, o, d, c, e, g, f, n, m, j, aa} : Finset (Fin 23)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {q, b, k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, p, o, d, c, e, g, f, n, m, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {q, b, k}), B.card = 2 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} : Finset (Fin 23)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {q, b, k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, p, o, d, c, e, g, f, n, m, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {q, b, k}), ∀ C ∈ ((P.filter fun B => {q, b, k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, p, o, d, c, e, g, f, n, m, j, aa} : Finset (Fin 23)), a ∉ B).image fun B => B \ {q, b, k}), B ≠ C → (B ∩ C).card ≤ 0)))) := by
  intro P hsize hmeet
  classical
  have unique (Q : Finset (Fin 23)) (hQ : Q.card = 4)
      (B C : Finset (Fin 23)) (hB : B ∈ P) (hC : C ∈ P)
      (hQB : Q ⊆ B) (hQC : Q ⊆ C) : B = C := by
    by_contra hne
    have hlo := Finset.card_le_card (Finset.subset_inter hQB hQC)
    have hhi := hmeet B hB C hC hne
    omega
  have hpack : P.card ≤ 1771 := by
    let U := P.biUnion fun B => B.powersetCard 4
    have hU : U.card = P.card * 5 := by
      change (P.biUnion fun B => B.powersetCard 4).card = P.card * 5
      rw [Finset.card_biUnion]
      · calc
          (∑ B ∈ P, (B.powersetCard 4).card) = ∑ _B ∈ P, (5 : ℕ) := by
            apply Finset.sum_congr rfl
            intro B hB
            rw [Finset.card_powersetCard, hsize B hB]
            decide
          _ = P.card * 5 := by simp
      · intro B hB C hC hne
        apply Finset.disjoint_left.mpr
        intro Q hQB hQC
        obtain ⟨hQB, hQ⟩ := Finset.mem_powersetCard.mp hQB
        obtain ⟨hQC, _⟩ := Finset.mem_powersetCard.mp hQC
        exact hne (unique Q hQ B C hB hC hQB hQC)
    have hsub : U ⊆ (Finset.univ : Finset (Fin 23)).powersetCard 4 := by
      intro Q hQ
      obtain ⟨B, _, hBQ⟩ := Finset.mem_biUnion.mp hQ
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hBQ).2⟩
    have hle := Finset.card_le_card hsub
    have htotal : ((Finset.univ : Finset (Fin 23)).powersetCard 4).card = 8855 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    omega
  refine ⟨hpack, ?_, ?_⟩
  · intro Q hQ
    apply Finset.card_le_one.mpr
    intro B hB C hC
    obtain ⟨hB, hQB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hC, hQC⟩ := Finset.mem_filter.mp hC
    exact unique Q hQ B C hB hC hQB hQC
  · have residual (A E D : Finset (Fin 23)) (l : ℕ)
        (hA : A.card = l) (hD : D ⊆ A ∪ E) :
        let F := P.filter fun B => A ⊆ B ∧ ∀ a ∈ E, a ∉ B
        let R := F.image fun B => B \ A
        R.card = F.card ∧ (∀ B ∈ R, B.card = 5 - l ∧ ∀ a ∈ D, a ∉ B) ∧
          (∀ B ∈ R, ∀ C ∈ R, B ≠ C → (B ∩ C).card ≤ 3 - l) := by
      dsimp
      refine ⟨?_, ?_, ?_⟩
      · first
        | apply Finset.card_image_of_injOn
        | apply Finset.card_image_iff.mpr
        intro B hB C hC heq
        have hAB := (Finset.mem_filter.mp hB).2.1
        have hAC := (Finset.mem_filter.mp hC).2.1
        ext a
        by_cases ha : a ∈ A
        · exact iff_of_true (hAB ha) (hAC ha)
        · have hh := congrArg (fun S : Finset (Fin 23) => a ∈ S) heq
          simpa only [Finset.mem_sdiff, ha, not_false_eq_true, and_true] using Iff.of_eq hh
      · intro B hB
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hCP, hAC, hEC⟩ := Finset.mem_filter.mp hC
        refine ⟨?_, ?_⟩
        · rw [Finset.card_sdiff_of_subset hAC, hsize C hCP, hA]
        · intro a ha hmem
          obtain haA | haE := Finset.mem_union.mp (hD ha)
          · exact (Finset.mem_sdiff.mp hmem).2 haA
          · exact hEC a haE (Finset.mem_sdiff.mp hmem).1
      · intro B hB C hC hne
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨hBP, hAB, _⟩ := Finset.mem_filter.mp hB'
        obtain ⟨hCP, hAC, _⟩ := Finset.mem_filter.mp hC'
        have hne' : B' ≠ C' := fun h => hne (congrArg (fun S => S \ A) h)
        have hbound := hmeet B' hBP C' hCP hne'
        have heq : (B' \ A) ∩ (C' \ A) = (B' ∩ C') \ A := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          tauto
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_inter hAB hAC), hA]
        exact Nat.sub_le_sub_right hbound l
    intro x y z w u v s r t q p o d c b e g f n m k j aa
    intros
    have hzr : z ≠ r := by assumption
    have hzc : z ≠ c := by assumption
    have hza : z ≠ aa := by assumption
    have hrc : r ≠ c := by assumption
    have hra : r ≠ aa := by assumption
    have hca : c ≠ aa := by assumption
    have hvg : v ≠ g := by assumption
    have hqb : q ≠ b := by assumption
    have hqk : q ≠ k := by assumption
    have hbk : b ≠ k := by assumption
    have h₁ : ({z, r, c, aa} : Finset (Fin 23)).card = 4 := by
      simp [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        hzr, hzc, hza, hrc, hra, hca]
    have h₂ : ({v, g} : Finset (Fin 23)).card = 2 := by
      simp [Finset.card_insert_of_notMem, Finset.mem_singleton, hvg]
    have h₃ : ({x} : Finset (Fin 23)).card = 1 := Finset.card_singleton x
    have h₄ : ({q, b, k} : Finset (Fin 23)).card = 3 := by
      simp [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton, hqb, hqk, hbk]
    let D : Finset (Fin 23) := {x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa}
    refine ⟨
      residual {z, r, c, aa} {x, y, w, u, v, s, t, q, p, o, d, b, e, g, f, n, m, k, j} D 4 h₁ ?_,
      residual {v, g} {x, y, z, w, u, s, r, t, q, p, o, d, c, b, e, f, n, m, k, j, aa} D 2 h₂ ?_,
      residual {x} {y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k, j, aa} D 1 h₃ ?_,
      residual {q, b, k} {x, y, z, w, u, v, s, r, t, p, o, d, c, e, g, f, n, m, j, aa} D 3 h₄ ?_⟩
    all_goals
      simp only [D, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, eq_self,
        true_or, or_true, true_and, and_true]
