import Mathlib

theorem Conjectures.MolsTen.CedarCompassCertificate : (∀ A B C D : Fin 10 → Fin 10 → Fin 10, ((((∀ i, Function.Surjective (A i)) ∧ (∀ j, Function.Injective fun i => A i j)) ∧ ((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Surjective fun i => B i j))) ∧ (((∀ i, Function.Bijective (C i)) ∧ (∀ j, Function.Injective fun i => C i j)) ∧ ((∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Bijective fun i => D i j)))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → ∀ S T U V W X : Finset _, ((((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 26 = 10 * S.card ^ 26 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 26 = 10 * T.card ^ 26) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 27 = 10 * S.card ^ 27 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 27 = 10 * T.card ^ 27)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 28 = 10 * S.card ^ 28 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 28 = 10 * T.card ^ 28) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 30 = 10 * S.card ^ 30 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 30 = 10 * T.card ^ 30)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 32 = 10 * S.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 32 = 10 * T.card ^ 32))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card)))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 26 = 10 * U.card ^ 26 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 26 = 10 * V.card ^ 26) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 27 = 10 * U.card ^ 27 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 27 = 10 * V.card ^ 27)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 28 = 10 * U.card ^ 28 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 28 = 10 * V.card ^ 28) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 30 = 10 * U.card ^ 30 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 30 = 10 * V.card ^ 30)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = a ∧ B i j ∈ U).card ^ 32 = 10 * U.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = b ∧ C i j ∈ V).card ^ 32 = 10 * V.card ^ 32))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ U ∧ C i j ∈ V).card = U.card * V.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ V ∧ B i j ∈ U).card = V.card * U.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ U ∧ C i j ∉ V).card = (10 - U.card) * (10 - V.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ V ∧ B i j ∉ U).card = (10 - V.card) * (10 - U.card))))) ∧ ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 26 = 10 * W.card ^ 26 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 26 = 10 * X.card ^ 26) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 27 = 10 * W.card ^ 27 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 27 = 10 * X.card ^ 27)) ∧ (((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 28 = 10 * W.card ^ 28 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 28 = 10 * X.card ^ 28) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 30 = 10 * W.card ^ 30 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 30 = 10 * X.card ^ 30)) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j = a ∧ C i j ∈ W).card ^ 32 = 10 * W.card ^ 32 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j = b ∧ D i j ∈ X).card ^ 32 = 10 * X.card ^ 32))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∈ W ∧ D i j ∈ X).card = W.card * X.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∈ X ∧ C i j ∈ W).card = X.card * W.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => C i j ∉ W ∧ D i j ∉ X).card = (10 - W.card) * (10 - X.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => D i j ∉ X ∧ C i j ∉ W).card = (10 - X.card) * (10 - W.card)))))) := by
  intro A B C D _ hAB hBC hCD S T U V W X
  have rect (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => F i j ∈ P ∧ G i j ∈ Q).card =
        P.card * Q.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (F p.1 p.2, G p.1 p.2))
    · intro p hp
      exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, hp⟩ := (Finite.injective_iff_bijective.mp h).2 q
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp⟩
      rw [← hp] at hq
      exact Finset.mem_product.mp hq
  have rev (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2))) :
      Function.Injective (fun p : Fin 10 × Fin 10 => (G p.1 p.2, F p.1 p.2)) := by
    intro p q he
    apply h
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have fiber (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P : Finset (Fin 10)) (a : Fin 10) :
      (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => F i j = a ∧ G i j ∈ P).card =
        P.card := by
    simpa using rect F G h {a} P
  have neg (F G : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (F p.1 p.2, G p.1 p.2)))
      (P Q : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i,j) : Fin 10 × Fin 10) => F i j ∉ P ∧ G i j ∉ Q).card =
        (10 - P.card) * (10 - Q.card) := by
    simpa [Finset.card_compl] using rect F G h Pᶜ Qᶜ
  have hBA := rev A B hAB
  have hCB := rev B C hBC
  have hDC := rev C D hCD
  simp only [fiber A B hAB, fiber B A hBA, fiber B C hBC, fiber C B hCB,
    fiber C D hCD, fiber D C hDC, rect A B hAB, rect B A hBA,
    rect B C hBC, rect C B hCB, rect C D hCD, rect D C hDC,
    neg A B hAB, neg B A hBA, neg B C hBC, neg C B hCB,
    neg C D hCD, neg D C hDC, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, and_self]
