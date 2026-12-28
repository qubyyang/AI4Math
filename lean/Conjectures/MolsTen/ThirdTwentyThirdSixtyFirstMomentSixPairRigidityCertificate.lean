import Mathlib

theorem Conjectures.MolsTen.ThirdTwentyThirdSixtyFirstMomentSixPairRigidityCertificate : (∀ (A B C D : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → (∀ i, Function.Bijective (D i)) → (∀ j, Function.Bijective fun i => D i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ C p.1 p.2 ∈ U).card + (S.card * T.card + S.card * U.card + T.card * U.card) = 10 * (S.card + T.card + U.card) + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card) ∧ (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∉ S ∧ B p.1 p.2 ∉ T ∧ D p.1 p.2 ∉ U).card + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ D p.1 p.2 ∈ U).card + 10 * (S.card + T.card + U.card) = 100 + (S.card * T.card + S.card * U.card + T.card * U.card)) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ B p.1 p.2 ∈ T).card ^ 3) = 10 * T.card ^ 3 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ B p.1 p.2 ∈ T).card ^ 23) = 10 * T.card ^ 23 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ B p.1 p.2 ∈ T).card ^ 61) = 10 * T.card ^ 61 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 3) = 10 * S.card ^ 3 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 23) = 10 * S.card ^ 23 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 61) = 10 * S.card ^ 61) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 3) = 10 * T.card ^ 3 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 23) = 10 * T.card ^ 23 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 61) = 10 * T.card ^ 61 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 3) = 10 * S.card ^ 3 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 23) = 10 * S.card ^ 23 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 61) = 10 * S.card ^ 61) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 3) = 10 * T.card ^ 3 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 23) = 10 * T.card ^ 23 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 61) = 10 * T.card ^ 61 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 3) = 10 * S.card ^ 3 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 23) = 10 * S.card ^ 23 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 61) = 10 * S.card ^ 61) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 3) = 10 * T.card ^ 3 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 23) = 10 * T.card ^ 23 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 61) = 10 * T.card ^ 61 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 3) = 10 * S.card ^ 3 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 23) = 10 * S.card ^ 23 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 61) = 10 * S.card ^ 61) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 3) = 10 * T.card ^ 3 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 23) = 10 * T.card ^ 23 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 61) = 10 * T.card ^ 61 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 3) = 10 * S.card ^ 3 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 23) = 10 * S.card ^ 23 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 61) = 10 * S.card ^ 61) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 3) = 10 * T.card ^ 3 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 23) = 10 * T.card ^ 23 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 61) = 10 * T.card ^ 61 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ C p.1 p.2 ∈ S).card ^ 3) = 10 * S.card ^ 3 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ C p.1 p.2 ∈ S).card ^ 23) = 10 * S.card ^ 23 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ C p.1 p.2 ∈ S).card ^ 61) = 10 * S.card ^ 61)) := by
  intro A B C D _ _ _ _ _ _ _ _ hAB hAC hAD hBC hBD hCD
  have pair (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (S T : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T).card =
        S.card * T.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (X p.1 p.2, Y p.1 p.2))
    · intro p hp
      simpa using hp
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, hp⟩ := (Finite.injective_iff_bijective.mp h).2 q
      refine ⟨p, ?_, hp⟩
      rw [← hp] at hq
      simpa using hq
  have rev (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2))) :
      Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, X p.1 p.2)) := by
    intro p q e
    exact h (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
  have single (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (S : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S).card = 10 * S.card := by
    simpa [Nat.mul_comm] using pair X Y h S Finset.univ
  have union (Z : Fin 10 → Fin 10 → Fin 10)
      (ha : Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, Z p.1 p.2)))
      (hb : Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, Z p.1 p.2)))
      (S T U : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ Z p.1 p.2 ∈ U).card +
        (S.card * T.card + S.card * U.card + T.card * U.card) =
      10 * (S.card + T.card + U.card) +
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U).card := by
    rw [Nat.mul_add, Nat.mul_add, ← pair A B hAB S T, ← pair A Z ha S U,
      ← pair B Z hb T U, ← single A B hAB S, ← single B A (rev A B hAB) T,
      ← single Z A (rev A Z ha) U]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases a : A p.1 p.2 ∈ S <;> by_cases b : B p.1 p.2 ∈ T <;>
      by_cases c : Z p.1 p.2 ∈ U <;> simp [a, b, c]
  have moment (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (T : Finset (Fin 10)) (n : ℕ) :
      (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card ^ n) = 10 * T.card ^ n := by
    have f (a : Fin 10) :
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card = T.card := by
      simpa using pair X Y h {a} T
    simp [f]
  refine ⟨union C hAC hBC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S T U
    have hu := union D hAD hBD S T U
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 10 × Fin 10)))
      (fun p => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ D p.1 p.2 ∈ U)
    simp only [not_or, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  · intro S T
    exact ⟨moment A B hAB T 3, moment A B hAB T 23, moment A B hAB T 61,
      moment B A (rev A B hAB) S 3, moment B A (rev A B hAB) S 23,
      moment B A (rev A B hAB) S 61⟩
  · intro S T
    exact ⟨moment A C hAC T 3, moment A C hAC T 23, moment A C hAC T 61,
      moment C A (rev A C hAC) S 3, moment C A (rev A C hAC) S 23,
      moment C A (rev A C hAC) S 61⟩
  · intro S T
    exact ⟨moment A D hAD T 3, moment A D hAD T 23, moment A D hAD T 61,
      moment D A (rev A D hAD) S 3, moment D A (rev A D hAD) S 23,
      moment D A (rev A D hAD) S 61⟩
  · intro S T
    exact ⟨moment B C hBC T 3, moment B C hBC T 23, moment B C hBC T 61,
      moment C B (rev B C hBC) S 3, moment C B (rev B C hBC) S 23,
      moment C B (rev B C hBC) S 61⟩
  · intro S T
    exact ⟨moment B D hBD T 3, moment B D hBD T 23, moment B D hBD T 61,
      moment D B (rev B D hBD) S 3, moment D B (rev B D hBD) S 23,
      moment D B (rev B D hBD) S 61⟩
  · intro S T
    exact ⟨moment C D hCD T 3, moment C D hCD T 23, moment C D hCD T 61,
      moment D C (rev C D hCD) S 3, moment D C (rev C D hCD) S 23,
      moment D C (rev C D hCD) S 61⟩
