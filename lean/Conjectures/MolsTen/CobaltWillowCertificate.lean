import Mathlib

theorem Conjectures.MolsTen.CobaltWillowCertificate : (∀ A B C D E : Fin 10 → Fin 10 → Fin 10, ((((∀ i, Function.Injective (A i)) ∧ (∀ j, Function.Surjective fun i => A i j)) ∧ ((∀ i, Function.Bijective (B i)) ∧ (∀ j, Function.Bijective fun i => B i j))) ∧ ((((∀ i, Function.Surjective (C i)) ∧ (∀ j, Function.Bijective fun i => C i j)) ∧ ((∀ i, Function.Bijective (D i)) ∧ (∀ j, Function.Surjective fun i => D i j))) ∧ ((∀ i, Function.Injective (E i)) ∧ (∀ j, Function.Injective fun i => E i j)))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (D p.1 p.2, E p.1 p.2)) → ∀ S T U V W X Y Z : Finset _, ((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 32 = 10 * S.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 32 = 10 * T.card ^ 32) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 34 = 10 * S.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 34 = 10 * T.card ^ 34)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 37 = 10 * S.card ^ 37 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 37 = 10 * T.card ^ 37) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 40 = 10 * S.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 40 = 10 * T.card ^ 40)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 42 = 10 * S.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 42 = 10 * T.card ^ 42))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 32 = 10 * U.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 32 = 10 * V.card ^ 32) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 34 = 10 * U.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 34 = 10 * V.card ^ 34)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 37 = 10 * U.card ^ 37 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 37 = 10 * V.card ^ 37) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 40 = 10 * U.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 40 = 10 * V.card ^ 40)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 42 = 10 * U.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 42 = 10 * V.card ^ 42))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card))))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 32 = 10 * W.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 32 = 10 * X.card ^ 32) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 34 = 10 * W.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 34 = 10 * X.card ^ 34)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 37 = 10 * W.card ^ 37 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 37 = 10 * X.card ^ 37) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 40 = 10 * W.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 40 = 10 * X.card ^ 40)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 42 = 10 * W.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 42 = 10 * X.card ^ 42))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 32 = 10 * Y.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 32 = 10 * Z.card ^ 32) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 34 = 10 * Y.card ^ 34 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 34 = 10 * Z.card ^ 34)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 37 = 10 * Y.card ^ 37 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 37 = 10 * Z.card ^ 37) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 40 = 10 * Y.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 40 = 10 * Z.card ^ 40)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 42 = 10 * Y.card ^ 42 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 42 = 10 * Z.card ^ 42))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ Y ∧ E i j ∈ Z).card = Y.card * Z.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∈ Z ∧ D i j ∈ Y).card = Z.card * Y.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ Y ∧ E i j ∉ Z).card = (10 - Y.card) * (10 - Z.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∉ Z ∧ D i j ∉ Y).card = (10 - Z.card) * (10 - Y.card))))))) := by
  intro A B C D E _ hAB hBC hCD hDE S T U V W X Y Z
  have rect (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) =>
        F i j ∈ P ∧ G i j ∈ Q).card = P.card * Q.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (F p.1 p.2, G p.1 p.2))
    · rintro ⟨i,j⟩ hp
      simpa using hp
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, hp⟩ := (Finite.injective_iff_bijective.mp h).2 q
      refine ⟨p, ?_, hp⟩
      rw [← hp] at hq
      rcases p with ⟨i,j⟩
      simpa using hq
  have flip (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)) :
      Function.Injective fun p : Fin 10 × Fin 10 => (G p.1 p.2, F p.1 p.2) := by
    intro p q he
    exact h (congrArg Prod.swap he)
  have moment (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2))
      (P : Finset (Fin 10)) (n : ℕ) :
      (∑ a, (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) =>
        F i j = a ∧ G i j ∈ P).card ^ n) = 10 * P.card ^ n := by
    have hh (a : Fin 10) :
        (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) =>
          F i j = a ∧ G i j ∈ P).card = P.card := by
      simpa using rect F G h {a} P
    simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have comp (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) =>
        F i j ∉ P ∧ G i j ∉ Q).card = (10 - P.card) * (10 - Q.card) := by
    simpa [Finset.card_compl] using rect F G h Pᶜ Qᶜ
  have hBA := flip A B hAB
  have hCB := flip B C hBC
  have hDC := flip C D hCD
  have hED := flip D E hDE
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨⟨⟨⟨moment B A hBA S 32, moment A B hAB T 32⟩,
        ⟨moment B A hBA S 34, moment A B hAB T 34⟩⟩,
        ⟨⟨⟨moment B A hBA S 37, moment A B hAB T 37⟩,
          ⟨moment B A hBA S 40, moment A B hAB T 40⟩⟩,
          ⟨moment B A hBA S 42, moment A B hAB T 42⟩⟩⟩,
        ⟨⟨rect A B hAB S T, rect B A hBA T S⟩,
         ⟨comp A B hAB S T, comp B A hBA T S⟩⟩⟩
  · exact ⟨⟨⟨⟨moment C B hCB U 32, moment B C hBC V 32⟩,
        ⟨moment C B hCB U 34, moment B C hBC V 34⟩⟩,
        ⟨⟨⟨moment C B hCB U 37, moment B C hBC V 37⟩,
          ⟨moment C B hCB U 40, moment B C hBC V 40⟩⟩,
          ⟨moment C B hCB U 42, moment B C hBC V 42⟩⟩⟩,
        ⟨⟨rect B C hBC U V, rect C B hCB V U⟩,
         ⟨comp B C hBC U V, comp C B hCB V U⟩⟩⟩
  · exact ⟨⟨⟨⟨moment D C hDC W 32, moment C D hCD X 32⟩,
        ⟨moment D C hDC W 34, moment C D hCD X 34⟩⟩,
        ⟨⟨⟨moment D C hDC W 37, moment C D hCD X 37⟩,
          ⟨moment D C hDC W 40, moment C D hCD X 40⟩⟩,
          ⟨moment D C hDC W 42, moment C D hCD X 42⟩⟩⟩,
        ⟨⟨rect C D hCD W X, rect D C hDC X W⟩,
         ⟨comp C D hCD W X, comp D C hDC X W⟩⟩⟩
  · exact ⟨⟨⟨⟨moment E D hED Y 32, moment D E hDE Z 32⟩,
        ⟨moment E D hED Y 34, moment D E hDE Z 34⟩⟩,
        ⟨⟨⟨moment E D hED Y 37, moment D E hDE Z 37⟩,
          ⟨moment E D hED Y 40, moment D E hDE Z 40⟩⟩,
          ⟨moment E D hED Y 42, moment D E hDE Z 42⟩⟩⟩,
        ⟨⟨rect D E hDE Y Z, rect E D hED Z Y⟩,
         ⟨comp D E hDE Y Z, comp E D hED Z Y⟩⟩⟩
