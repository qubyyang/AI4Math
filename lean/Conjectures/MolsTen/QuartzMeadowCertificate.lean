import Mathlib

theorem Conjectures.MolsTen.QuartzMeadowCertificate : (∀ A B C D E : Fin 10 → Fin 10 → Fin 10, ((((∀ i, Function.Surjective (A i)) ∧ (∀ j, Function.Injective fun i => A i j)) ∧ ((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Surjective fun i => B i j))) ∧ ((((∀ i, Function.Bijective (C i)) ∧ (∀ j, Function.Injective fun i => C i j)) ∧ ((∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Bijective fun i => D i j))) ∧ ((∀ i, Function.Surjective (E i)) ∧ (∀ j, Function.Bijective fun i => E i j)))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (D p.1 p.2, E p.1 p.2)) → ∀ S T U V W X Y Z : Finset _, ((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 33 = 10 * S.card ^ 33 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 33 = 10 * T.card ^ 33) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 35 = 10 * S.card ^ 35 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 35 = 10 * T.card ^ 35)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 36 = 10 * S.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 36 = 10 * T.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 38 = 10 * S.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 38 = 10 * T.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 39 = 10 * S.card ^ 39 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 39 = 10 * T.card ^ 39))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 33 = 10 * U.card ^ 33 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 33 = 10 * V.card ^ 33) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 35 = 10 * U.card ^ 35 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 35 = 10 * V.card ^ 35)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 36 = 10 * U.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 36 = 10 * V.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 38 = 10 * U.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 38 = 10 * V.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 39 = 10 * U.card ^ 39 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 39 = 10 * V.card ^ 39))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card))))) ∧ (((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 33 = 10 * W.card ^ 33 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 33 = 10 * X.card ^ 33) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 35 = 10 * W.card ^ 35 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 35 = 10 * X.card ^ 35)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 36 = 10 * W.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 36 = 10 * X.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 38 = 10 * W.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 38 = 10 * X.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 39 = 10 * W.card ^ 39 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 39 = 10 * X.card ^ 39))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 33 = 10 * Y.card ^ 33 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 33 = 10 * Z.card ^ 33) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 35 = 10 * Y.card ^ 35 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 35 = 10 * Z.card ^ 35)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 36 = 10 * Y.card ^ 36 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 36 = 10 * Z.card ^ 36) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 38 = 10 * Y.card ^ 38 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 38 = 10 * Z.card ^ 38)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j = a ∧ D i j ∈ Y).card ^ 39 = 10 * Y.card ^ 39 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = b ∧ E i j ∈ Z).card ^ 39 = 10 * Z.card ^ 39))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ Y ∧ E i j ∈ Z).card = Y.card * Z.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∈ Z ∧ D i j ∈ Y).card = Z.card * Y.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ Y ∧ E i j ∉ Z).card = (10 - Y.card) * (10 - Z.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => E i j ∉ Z ∧ D i j ∉ Y).card = (10 - Z.card) * (10 - Y.card))))))) := by
  intro A B C D E _ hAB hBC hCD hDE S T U V W X Y Z
  have rect (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        F i j ∈ P ∧ G i j ∈ Q).card = P.card * Q.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (F p.1 p.2, G p.1 p.2))
    · intro p hp
      exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, hp⟩ := (Finite.injective_iff_bijective.mp h).2 q
      subst q
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact Finset.mem_product.mp hq
  have rev (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2))) :
      Function.Injective (fun p : Fin 10 × Fin 10 => (G p.1 p.2, F p.1 p.2)) := by
    intro p q he
    exact h (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have fiber (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P : Finset (Fin 10)) (a : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        F i j = a ∧ G i j ∈ P).card = P.card := by
    simpa only [Finset.mem_singleton, Finset.card_singleton, one_mul] using
      rect F G h {a} P
  have comp (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        F i j ∉ P ∧ G i j ∉ Q).card = (10 - P.card) * (10 - Q.card) := by
    simpa only [Finset.mem_compl, Finset.card_compl, Fintype.card_fin] using
      rect F G h Pᶜ Qᶜ
  have hBA := rev A B hAB
  have hCB := rev B C hBC
  have hDC := rev C D hCD
  have hED := rev D E hDE
  simp only [fiber A B hAB, fiber B A hBA, fiber B C hBC, fiber C B hCB,
    fiber C D hCD, fiber D C hDC, fiber D E hDE, fiber E D hED,
    rect A B hAB, rect B A hBA, rect B C hBC, rect C B hCB,
    rect C D hCD, rect D C hDC, rect D E hDE, rect E D hED,
    comp A B hAB, comp B A hBA, comp B C hBC, comp C B hCB,
    comp C D hCD, comp D C hDC, comp D E hDE, comp E D hED,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    and_self]
