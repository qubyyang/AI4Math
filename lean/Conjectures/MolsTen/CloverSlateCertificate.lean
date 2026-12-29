import Mathlib

theorem Conjectures.MolsTen.CloverSlateCertificate : (∀ A B C D E : Fin 10 → Fin 10 → Fin 10, (((∀ i, Function.Surjective (A i)) ∧ (∀ j, Function.Injective fun i => A i j)) ∧ ((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Surjective fun i => B i j))) ∧ (((∀ i, Function.Injective (C i)) ∧ (∀ j, Function.Injective fun i => C i j)) ∧ (((∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective fun i => D i j)) ∧ ((∀ i, Function.Injective (E i)) ∧ (∀ j, Function.Injective fun i => E i j)))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (D p.1 p.2, E p.1 p.2)) → ∀ S T U V W X Y Z : Finset _, ((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 38 = 10 * S.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 38 = 10 * T.card ^ 38) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 44 = 10 * S.card ^ 44 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 44 = 10 * T.card ^ 44) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 51 = 10 * S.card ^ 51 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 51 = 10 * T.card ^ 51))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 60 = 10 * S.card ^ 60 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 60 = 10 * T.card ^ 60) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 69 = 10 * S.card ^ 69 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 69 = 10 * T.card ^ 69))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 38 = 10 * U.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 38 = 10 * V.card ^ 38) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 44 = 10 * U.card ^ 44 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 44 = 10 * V.card ^ 44) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 51 = 10 * U.card ^ 51 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 51 = 10 * V.card ^ 51))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 60 = 10 * U.card ^ 60 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 60 = 10 * V.card ^ 60) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 69 = 10 * U.card ^ 69 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 69 = 10 * V.card ^ 69))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 38 = 10 * W.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 38 = 10 * X.card ^ 38) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 44 = 10 * W.card ^ 44 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 44 = 10 * X.card ^ 44) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 51 = 10 * W.card ^ 51 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 51 = 10 * X.card ^ 51))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 60 = 10 * W.card ^ 60 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 60 = 10 * X.card ^ 60) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 69 = 10 * W.card ^ 69 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 69 = 10 * X.card ^ 69))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card)))))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 38 = 10 * Y.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 38 = 10 * Z.card ^ 38) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 44 = 10 * Y.card ^ 44 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 44 = 10 * Z.card ^ 44) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 51 = 10 * Y.card ^ 51 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 51 = 10 * Z.card ^ 51))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 60 = 10 * Y.card ^ 60 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 60 = 10 * Z.card ^ 60) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 69 = 10 * Y.card ^ 69 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 69 = 10 * Z.card ^ 69))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ Y ∧ E i j ∈ Z).card = Y.card * Z.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∈ Z ∧ D i j ∈ Y).card = Z.card * Y.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ Y ∧ E i j ∉ Z).card = (10 - Y.card) * (10 - Z.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∉ Z ∧ D i j ∉ Y).card = (10 - Z.card) * (10 - Y.card)))))) := by
  classical
  intro A B C D E _ hAB hBC hCD hDE S T U V W X Y Z
  have swapInj (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2))) :
      Function.Injective (fun p : Fin 10 × Fin 10 => (G p.1 p.2, F p.1 p.2)) := by
    intro p q hpq
    apply h
    exact congrArg Prod.swap hpq
  have rect (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter (fun ((i, j) : Fin 10 × Fin 10) => F i j ∈ P ∧ G i j ∈ Q)).card =
        P.card * Q.card := by
    have hs : Function.Surjective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)) := by
      first
      | exact Finite.surjective_of_injective h
      | exact? 
    calc
      _ = (P.product Q).card := by
        refine Finset.card_bij (fun p _ => (F p.1 p.2, G p.1 p.2)) ?_ ?_ ?_
        · rintro ⟨i, j⟩ hp
          exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
        · intro p _ q _ hpq
          exact h hpq
        · intro q hq
          obtain ⟨⟨i, j⟩, he⟩ := hs q
          refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
          rw [← he] at hq
          exact Finset.mem_product.mp hq
      _ = _ := Finset.card_product P Q
  have complRect (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter (fun ((i, j) : Fin 10 × Fin 10) => F i j ∉ P ∧ G i j ∉ Q)).card =
        (10 - P.card) * (10 - Q.card) := by
    simpa only [Finset.mem_compl, Finset.card_compl, Fintype.card_fin] using
      rect F G h Pᶜ Qᶜ
  have moment (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P : Finset (Fin 10)) (n : ℕ) :
      (∑ a : Fin 10, (Finset.univ.filter (fun ((i, j) : Fin 10 × Fin 10) =>
        G i j = a ∧ F i j ∈ P)).card ^ n) = 10 * P.card ^ n := by
    have fiber (a : Fin 10) :
        (Finset.univ.filter (fun ((i, j) : Fin 10 × Fin 10) =>
          G i j = a ∧ F i j ∈ P)).card = P.card := by
      simpa only [Finset.mem_singleton, Finset.card_singleton, one_mul] using
        rect G F (swapInj F G h) ({a} : Finset (Fin 10)) P
    simp [fiber, Finset.sum_const, nsmul_eq_mul]
  have hBA := swapInj A B hAB
  have hCB := swapInj B C hBC
  have hDC := swapInj C D hCD
  have hED := swapInj D E hDE
  simp only [moment A B hAB, moment B A hBA, moment B C hBC, moment C B hCB,
    moment C D hCD, moment D C hDC, moment D E hDE, moment E D hED,
    rect A B hAB, rect B A hBA, rect B C hBC, rect C B hCB,
    rect C D hCD, rect D C hDC, rect D E hDE, rect E D hED,
    complRect A B hAB, complRect B A hBA, complRect B C hBC, complRect C B hCB,
    complRect C D hCD, complRect D C hDC, complRect D E hDE, complRect E D hED,
    true_and, and_true]
