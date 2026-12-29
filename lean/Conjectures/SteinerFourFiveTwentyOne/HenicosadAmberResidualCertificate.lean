import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.HenicosadAmberResidualCertificate : (∀ (P : Finset (Finset _)), (∀ B ∈ P, B.card = 5) → (∀ B ∈ P, ∀ C ∈ P, B ≠ C → (B ∩ C).card ≤ 3) → P.card ≤ 1197 ∧ (∀ Q : Finset _, Q.card = 4 → (P.filter fun B => Q ⊆ B).card ≤ 1) ∧ (∀ x y z w u v s r t q p o d c b e g f n m k : Fin 21, x ≠ y → x ≠ z → x ≠ w → x ≠ u → x ≠ v → x ≠ s → x ≠ r → x ≠ t → x ≠ q → x ≠ p → x ≠ o → x ≠ d → x ≠ c → x ≠ b → x ≠ e → x ≠ g → x ≠ f → x ≠ n → x ≠ m → x ≠ k → y ≠ z → y ≠ w → y ≠ u → y ≠ v → y ≠ s → y ≠ r → y ≠ t → y ≠ q → y ≠ p → y ≠ o → y ≠ d → y ≠ c → y ≠ b → y ≠ e → y ≠ g → y ≠ f → y ≠ n → y ≠ m → y ≠ k → z ≠ w → z ≠ u → z ≠ v → z ≠ s → z ≠ r → z ≠ t → z ≠ q → z ≠ p → z ≠ o → z ≠ d → z ≠ c → z ≠ b → z ≠ e → z ≠ g → z ≠ f → z ≠ n → z ≠ m → z ≠ k → w ≠ u → w ≠ v → w ≠ s → w ≠ r → w ≠ t → w ≠ q → w ≠ p → w ≠ o → w ≠ d → w ≠ c → w ≠ b → w ≠ e → w ≠ g → w ≠ f → w ≠ n → w ≠ m → w ≠ k → u ≠ v → u ≠ s → u ≠ r → u ≠ t → u ≠ q → u ≠ p → u ≠ o → u ≠ d → u ≠ c → u ≠ b → u ≠ e → u ≠ g → u ≠ f → u ≠ n → u ≠ m → u ≠ k → v ≠ s → v ≠ r → v ≠ t → v ≠ q → v ≠ p → v ≠ o → v ≠ d → v ≠ c → v ≠ b → v ≠ e → v ≠ g → v ≠ f → v ≠ n → v ≠ m → v ≠ k → s ≠ r → s ≠ t → s ≠ q → s ≠ p → s ≠ o → s ≠ d → s ≠ c → s ≠ b → s ≠ e → s ≠ g → s ≠ f → s ≠ n → s ≠ m → s ≠ k → r ≠ t → r ≠ q → r ≠ p → r ≠ o → r ≠ d → r ≠ c → r ≠ b → r ≠ e → r ≠ g → r ≠ f → r ≠ n → r ≠ m → r ≠ k → t ≠ q → t ≠ p → t ≠ o → t ≠ d → t ≠ c → t ≠ b → t ≠ e → t ≠ g → t ≠ f → t ≠ n → t ≠ m → t ≠ k → q ≠ p → q ≠ o → q ≠ d → q ≠ c → q ≠ b → q ≠ e → q ≠ g → q ≠ f → q ≠ n → q ≠ m → q ≠ k → p ≠ o → p ≠ d → p ≠ c → p ≠ b → p ≠ e → p ≠ g → p ≠ f → p ≠ n → p ≠ m → p ≠ k → o ≠ d → o ≠ c → o ≠ b → o ≠ e → o ≠ g → o ≠ f → o ≠ n → o ≠ m → o ≠ k → d ≠ c → d ≠ b → d ≠ e → d ≠ g → d ≠ f → d ≠ n → d ≠ m → d ≠ k → c ≠ b → c ≠ e → c ≠ g → c ≠ f → c ≠ n → c ≠ m → c ≠ k → b ≠ e → b ≠ g → b ≠ f → b ≠ n → b ≠ m → b ≠ k → e ≠ g → e ≠ f → e ≠ n → e ≠ m → e ≠ k → g ≠ f → g ≠ n → g ≠ m → g ≠ k → f ≠ n → f ≠ m → f ≠ k → n ≠ m → n ≠ k → m ≠ k → (((P.filter fun B => {z, o} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, o}).card = (P.filter fun B => {z, o} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {z, o} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, o}), B.card = 3 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {z, o} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, o}), ∀ C ∈ ((P.filter fun B => {z, o} ⊆ B ∧ ∀ a ∈ ({x, y, w, u, v, s, r, t, q, p, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {z, o}), B ≠ C → (B ∩ C).card ≤ 1)) ∧ (((P.filter fun B => {x, u, t, g} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, c, b, e, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, g}).card = (P.filter fun B => {x, u, t, g} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, c, b, e, f, n, m, k} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {x, u, t, g} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, c, b, e, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, g}), B.card = 1 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {x, u, t, g} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, c, b, e, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, g}), ∀ C ∈ ((P.filter fun B => {x, u, t, g} ⊆ B ∧ ∀ a ∈ ({y, z, w, v, s, r, q, p, o, d, c, b, e, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {x, u, t, g}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {y, s, b} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, r, t, q, p, o, d, c, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, s, b}).card = (P.filter fun B => {y, s, b} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, r, t, q, p, o, d, c, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {y, s, b} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, r, t, q, p, o, d, c, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, s, b}), B.card = 2 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {y, s, b} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, r, t, q, p, o, d, c, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, s, b}), ∀ C ∈ ((P.filter fun B => {y, s, b} ⊆ B ∧ ∀ a ∈ ({x, z, w, u, v, r, t, q, p, o, d, c, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B).image fun B => B \ {y, s, b}), B ≠ C → (B ∩ C).card ≤ 0)) ∧ (((P.filter fun B => {k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m} : Finset (Fin 21)), a ∉ B).image fun B => B \ {k}).card = (P.filter fun B => {k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m} : Finset (Fin 21)), a ∉ B).card ∧ (∀ B ∈ ((P.filter fun B => {k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m} : Finset (Fin 21)), a ∉ B).image fun B => B \ {k}), B.card = 4 ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m, k} : Finset (Fin 21)), a ∉ B) ∧ (∀ B ∈ ((P.filter fun B => {k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m} : Finset (Fin 21)), a ∉ B).image fun B => B \ {k}), ∀ C ∈ ((P.filter fun B => {k} ⊆ B ∧ ∀ a ∈ ({x, y, z, w, u, v, s, r, t, q, p, o, d, c, b, e, g, f, n, m} : Finset (Fin 21)), a ∉ B).image fun B => B \ {k}), B ≠ C → (B ∩ C).card ≤ 2)))) := by
  intro P hP hI
  have hQ : ∀ Q : Finset (Fin 21), Q.card = 4 →
      (P.filter fun B => Q ⊆ B).card ≤ 1 := by
    intro Q hq
    apply Finset.card_le_one.mpr
    intro B hb C hc
    obtain ⟨hb, hB⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc, hC⟩ := Finset.mem_filter.mp hc
    by_contra h
    have := hI B hb C hc h
    have := Finset.card_le_card (Finset.subset_inter hB hC)
    omega
  refine ⟨?_, hQ, ?_⟩
  · let U := (Finset.univ : Finset (Fin 21)).powersetCard 4
    have hs : ∑ B ∈ P, (B.powersetCard 4).card = P.card * 5 := by
      calc
        _ = ∑ _B ∈ P, 5 := by
          apply Finset.sum_congr rfl
          intro B hb
          rw [Finset.card_powersetCard, hP B hb]
          decide
        _ = _ := by simp
    have ht : ∑ B ∈ P, (B.powersetCard 4).card =
        ∑ Q ∈ U, (P.filter fun B => Q ⊆ B).card := by
      calc
        _ = ∑ B ∈ P, ∑ Q ∈ U, if Q ⊆ B then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro B _
          rw [← Finset.sum_filter]
          have he : U.filter (fun Q => Q ⊆ B) = B.powersetCard 4 := by
            ext Q
            simp [U, Finset.mem_powersetCard, and_comm]
          rw [he]
          simp
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro Q _
          rw [← Finset.sum_filter]
          simp
    have hl : ∑ Q ∈ U, (P.filter fun B => Q ⊆ B).card ≤ ∑ _Q ∈ U, 1 := by
      apply Finset.sum_le_sum
      intro Q h
      exact hQ Q (Finset.mem_powersetCard.mp h).2
    have hu : U.card = 5985 := by
      simp only [U, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [← ht, hs] at hl
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hu] at hl
    omega
  · have aux (S D A : Finset (Fin 21)) (i j : ℕ)
        (hi : 5 - S.card = i) (hj : 3 - S.card ≤ j)
        (ha : A ⊆ S ∪ D) :
        let T := P.filter fun B => S ⊆ B ∧ ∀ a ∈ D, a ∉ B
        (T.image fun B => B \ S).card = T.card ∧
        (∀ B ∈ (T.image fun B => B \ S), B.card = i ∧ ∀ a ∈ A, a ∉ B) ∧
        (∀ B ∈ (T.image fun B => B \ S), ∀ C ∈ (T.image fun B => B \ S),
          B ≠ C → (B ∩ C).card ≤ j) := by
        intro T
        refine ⟨Finset.card_image_iff.mpr ?_, ?_, ?_⟩
        · intro B hb C hc he
          have hB := (Finset.mem_filter.mp hb).2.1
          have hC := (Finset.mem_filter.mp hc).2.1
          change B \ S = C \ S at he
          calc
            B = B \ S ∪ S := (Finset.sdiff_union_of_subset hB).symm
            _ = C \ S ∪ S := by rw [he]
            _ = C := Finset.sdiff_union_of_subset hC
        · intro B hb
          obtain ⟨X, hx, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨hx, hs, hd⟩ := Finset.mem_filter.mp hx
          refine ⟨?_, ?_⟩
          · rw [Finset.card_sdiff_of_subset hs, hP X hx, hi]
          · intro a hA hmem
            obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hmem
            exact hd a ((Finset.mem_union.mp (ha hA)).resolve_left hn) hm
        · intro B hb C hc hne
          obtain ⟨X, hx, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hx, hs, _⟩ := Finset.mem_filter.mp hx
          obtain ⟨hy, ht, _⟩ := Finset.mem_filter.mp hy
          have hl := hI X hx Y hy (by intro e; subst Y; exact hne rfl)
          have he : (X \ S) ∩ (Y \ S) = (X ∩ Y) \ S := by
            ext a
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            tauto
          rw [he, Finset.card_sdiff_of_subset (Finset.subset_inter hs ht)]
          omega
    intro x y z w u v s r t q p o d c b e g f n m k
    intros
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      apply aux
      · simp [Finset.card_insert_of_notMem, *]
      · simp [Finset.card_insert_of_notMem, *]
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at ha ⊢
        rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst a <;> simp
