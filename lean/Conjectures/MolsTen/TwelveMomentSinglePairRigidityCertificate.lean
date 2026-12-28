import Mathlib

theorem Conjectures.MolsTen.TwelveMomentSinglePairRigidityCertificate : (∀ (A B C D : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → (∀ i, Function.Bijective (D i)) → (∀ j, Function.Bijective fun i => D i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S ∨ C p.1 p.2 ∈ T ∨ D p.1 p.2 ∈ U).card + (S.card * T.card + S.card * U.card + T.card * U.card) = 10 * (S.card + T.card + U.card) + (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ T ∧ D p.1 p.2 ∈ U).card) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 29) = 10 * T.card ^ 29 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 67) = 10 * T.card ^ 67 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 127) = 10 * T.card ^ 127 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 191) = 10 * T.card ^ 191 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 257) = 10 * T.card ^ 257 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 337) = 10 * T.card ^ 337 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 409) = 10 * T.card ^ 409 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 491) = 10 * T.card ^ 491 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 571) = 10 * T.card ^ 571 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 653) = 10 * T.card ^ 653 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 739) = 10 * T.card ^ 739 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card ^ 823) = 10 * T.card ^ 823 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 29) = 10 * S.card ^ 29 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 67) = 10 * S.card ^ 67 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 127) = 10 * S.card ^ 127 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 191) = 10 * S.card ^ 191 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 257) = 10 * S.card ^ 257 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 337) = 10 * S.card ^ 337 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 409) = 10 * S.card ^ 409 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 491) = 10 * S.card ^ 491 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 571) = 10 * S.card ^ 571 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 653) = 10 * S.card ^ 653 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 739) = 10 * S.card ^ 739 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card ^ 823) = 10 * S.card ^ 823)) := by
  intro A B C D _ _ _ _ _ _ _ _ _ _ hAD hBC hBD hCD
  have pairCard (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (S T : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T).card = S.card * T.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => (X p.1 p.2, Y p.1 p.2)) ?_ ?_ ?_
    · intro p hp
      simpa using hp
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, hp⟩ := (Finite.injective_iff_bijective.mp h).surjective q
      refine ⟨p, ?_, hp⟩
      rw [← hp] at hq
      simpa using hq
  constructor
  · intro S T U
    have hB := pairCard B C hBC S Finset.univ
    have hC := pairCard B C hBC Finset.univ T
    have hD := pairCard B D hBD Finset.univ U
    simp only [Finset.mem_univ, and_true, true_and, Finset.card_univ,
      Fintype.card_fin] at hB hC hD
    have h1 := pairCard B C hBC S T
    have h2 := pairCard B D hBD S U
    have h3 := pairCard C D hCD T U
    rw [← h1, ← h2, ← h3, Nat.mul_add, Nat.mul_add,
      Nat.mul_comm 10 S.card, ← hB, ← hC, ← hD]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases hb : B p.1 p.2 ∈ S <;>
      by_cases hc : C p.1 p.2 ∈ T <;>
      by_cases hd : D p.1 p.2 ∈ U <;>
      simp [hb, hc, hd]
  · intro S T
    have hDA : Function.Injective
        (fun p : Fin 10 × Fin 10 => (D p.1 p.2, A p.1 p.2)) := by
      intro p q e
      exact hAD (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
    have f (a : Fin 10) :
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          D p.1 p.2 = a ∧ A p.1 p.2 ∈ T).card = T.card := by
      simpa using pairCard D A hDA {a} T
    have g (b : Fin 10) :
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          A p.1 p.2 = b ∧ D p.1 p.2 ∈ S).card = S.card := by
      simpa using pairCard A D hAD {b} S
    simp only [f, g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, and_self]
