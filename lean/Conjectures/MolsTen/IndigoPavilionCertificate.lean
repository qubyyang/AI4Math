import Mathlib

theorem Conjectures.MolsTen.IndigoPavilionCertificate : (∀ A B C D E : Fin 10 → Fin 10 → Fin 10, ((((∀ i, Function.Surjective (A i)) ∧ (∀ j, Function.Bijective fun i => A i j)) ∧ ((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Injective fun i => B i j))) ∧ ((((∀ i, Function.Bijective (C i)) ∧ (∀ j, Function.Surjective fun i => C i j)) ∧ ((∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective fun i => D i j))) ∧ ((∀ i, Function.Surjective (E i)) ∧ (∀ j, Function.Injective fun i => E i j)))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (D p.1 p.2, E p.1 p.2)) → ∀ S T U V W X Y Z : Finset _, ((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 32 = 10 * S.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 32 = 10 * T.card ^ 32) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 36 = 10 * S.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 36 = 10 * T.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 40 = 10 * S.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 40 = 10 * T.card ^ 40))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 45 = 10 * S.card ^ 45 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 45 = 10 * T.card ^ 45) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 48 = 10 * S.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 48 = 10 * T.card ^ 48))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 32 = 10 * U.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 32 = 10 * V.card ^ 32) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 36 = 10 * U.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 36 = 10 * V.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 40 = 10 * U.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 40 = 10 * V.card ^ 40))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 45 = 10 * U.card ^ 45 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 45 = 10 * V.card ^ 45) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 48 = 10 * U.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 48 = 10 * V.card ^ 48))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 32 = 10 * W.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 32 = 10 * X.card ^ 32) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 36 = 10 * W.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 36 = 10 * X.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 40 = 10 * W.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 40 = 10 * X.card ^ 40))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 45 = 10 * W.card ^ 45 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 45 = 10 * X.card ^ 45) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 48 = 10 * W.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 48 = 10 * X.card ^ 48))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card)))))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 32 = 10 * Y.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 32 = 10 * Z.card ^ 32) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 36 = 10 * Y.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 36 = 10 * Z.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 40 = 10 * Y.card ^ 40 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 40 = 10 * Z.card ^ 40))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 45 = 10 * Y.card ^ 45 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 45 = 10 * Z.card ^ 45) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 48 = 10 * Y.card ^ 48 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 48 = 10 * Z.card ^ 48))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ Y ∧ E i j ∈ Z).card = Y.card * Z.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∈ Z ∧ D i j ∈ Y).card = Z.card * Y.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ Y ∧ E i j ∉ Z).card = (10 - Y.card) * (10 - Z.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∉ Z ∧ D i j ∉ Y).card = (10 - Z.card) * (10 - Y.card)))))) := by
  intro A B C D E _ hAB hBC hCD hDE S T U V W X Y Z
  have swapPair (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2))) :
      Function.Injective (fun p : Fin 10 × Fin 10 => (G p.1 p.2, F p.1 p.2)) := by
    intro p q hpq
    apply h
    exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
  have rect (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        F i j ∈ P ∧ G i j ∈ Q).card = P.card * Q.card := by
    let f : Fin 10 × Fin 10 → Fin 10 × Fin 10 := fun p => (F p.1 p.2, G p.1 p.2)
    have hf : Function.Injective f := h
    have hs : Function.Surjective f := Finite.surjective_of_injective hf
    let L := Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
      F i j ∈ P ∧ G i j ∈ Q
    have himage : L.image f = P ×ˢ Q := by
      ext q
      rw [Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨i, j⟩, hm, rfl⟩
        simpa [L, f] using hm
      · intro hm
        obtain ⟨⟨i, j⟩, he⟩ := hs q
        refine ⟨(i, j), ?_, he⟩
        rw [← he] at hm
        simpa [L, f] using hm
    change L.card = P.card * Q.card
    rw [← Finset.card_image_of_injective L hf, himage, Finset.card_product]
  have fiber (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P : Finset (Fin 10)) (a : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        G i j = a ∧ F i j ∈ P).card = P.card := by
    have he :
        (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
          G i j = a ∧ F i j ∈ P) =
        (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
          G i j ∈ ({a} : Finset (Fin 10)) ∧ F i j ∈ P) := by
      ext p
      rcases p with ⟨i, j⟩
      simp
    rw [he, rect G F (swapPair F G h)]
    simp
  have outside (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        F i j ∉ P ∧ G i j ∉ Q).card = (10 - P.card) * (10 - Q.card) := by
    have he :
        (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
          F i j ∉ P ∧ G i j ∉ Q) =
        (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
          F i j ∈ Pᶜ ∧ G i j ∈ Qᶜ) := by
      ext p
      rcases p with ⟨i, j⟩
      simp
    rw [he, rect F G h]
    simp [Finset.card_compl]
  have hBA := swapPair A B hAB
  have hCB := swapPair B C hBC
  have hDC := swapPair C D hCD
  have hED := swapPair D E hDE
  simp only [fiber A B hAB, fiber B A hBA, fiber B C hBC, fiber C B hCB,
    fiber C D hCD, fiber D C hDC, fiber D E hDE, fiber E D hED,
    rect A B hAB, rect B A hBA, rect B C hBC, rect C B hCB,
    rect C D hCD, rect D C hDC, rect D E hDE, rect E D hED,
    outside A B hAB, outside B A hBA, outside B C hBC, outside C B hCB,
    outside C D hCD, outside D C hDC, outside D E hDE, outside E D hED,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;>
    repeat' constructor
