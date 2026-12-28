import Mathlib

theorem Conjectures.MolsTen.TwentiethTwentyFourthMomentTwoPairFiberRigidityCertificate : (∀ (A B C D : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → (∀ i, Function.Bijective (D i)) → (∀ j, Function.Bijective fun i => D i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ C p.1 p.2 ∈ U).card + (S.card * T.card + S.card * U.card + T.card * U.card) = 10 * (S.card + T.card + U.card) + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card) ∧ (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∉ S ∧ B p.1 p.2 ∉ T ∧ D p.1 p.2 ∉ U).card + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ D p.1 p.2 ∈ U).card + 10 * (S.card + T.card + U.card) = 100 + (S.card * T.card + S.card * U.card + T.card * U.card)) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 20) = 10 * T.card ^ 20 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 24) = 10 * T.card ^ 24 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 20) = 10 * S.card ^ 20 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 24) = 10 * S.card ^ 24) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 20) = 10 * T.card ^ 20 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 24) = 10 * T.card ^ 24 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 20) = 10 * S.card ^ 20 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 24) = 10 * S.card ^ 24)) := by
  intro A B C D _ _ _ _ _ _ _ _ hAB hAC hAD hBC hBD hCD
  have pair (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (S T : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T).card = S.card * T.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (X p.1 p.2, Y p.1 p.2))
    · intro p hp
      simpa using hp
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, hp⟩ := (Finite.injective_iff_bijective.mp h).surjective q
      refine ⟨p, ?_, hp⟩
      rw [← hp] at hq
      simpa using hq
  have triple (X Y Z : Fin 10 → Fin 10 → Fin 10)
      (hXY : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (hXZ : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Z p.1 p.2)))
      (hYZ : Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, Z p.1 p.2)))
      (S T U : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        X p.1 p.2 ∈ S ∨ Y p.1 p.2 ∈ T ∨ Z p.1 p.2 ∈ U).card +
        (S.card * T.card + S.card * U.card + T.card * U.card) =
      10 * (S.card + T.card + U.card) +
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U).card := by
    have hx := pair X Y hXY S Finset.univ
    have hy := pair X Y hXY Finset.univ T
    have hz := pair X Z hXZ Finset.univ U
    simp only [Finset.mem_univ, and_true, true_and, Finset.card_univ,
      Fintype.card_fin, Nat.mul_comm _ 10] at hx hy hz
    rw [Nat.mul_add, Nat.mul_add, ← hx, ← hy, ← hz,
      ← pair X Y hXY S T, ← pair X Z hXZ S U, ← pair Y Z hYZ T U]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases x : X p.1 p.2 ∈ S <;> by_cases y : Y p.1 p.2 ∈ T <;>
      by_cases z : Z p.1 p.2 ∈ U <;> simp [x, y, z]
  have moments (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (S T : Finset (Fin 10)) (n : ℕ) :
      (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card ^ n) = 10 * T.card ^ n ∧
      (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        Y p.1 p.2 = b ∧ X p.1 p.2 ∈ S).card ^ n) = 10 * S.card ^ n := by
    have f (a : Fin 10) :
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card = T.card := by
      simpa using pair X Y h {a} T
    have g (b : Fin 10) :
        (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
          Y p.1 p.2 = b ∧ X p.1 p.2 ∈ S).card = S.card := by
      simpa [and_comm] using pair X Y h S {b}
    simp [f, g]
  refine ⟨triple A B C hAB hAC hBC, ?_, ?_, ?_⟩
  · intro S T U
    have ht := triple A B D hAB hAD hBD S T U
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 10 × Fin 10)))
      (fun p => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ D p.1 p.2 ∈ U)
    simp only [not_or, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  · intro S T
    exact ⟨(moments A C hAC S T 20).1, (moments A C hAC S T 24).1,
      (moments A C hAC S T 20).2, (moments A C hAC S T 24).2⟩
  · intro S T
    exact ⟨(moments B D hBD S T 20).1, (moments B D hBD S T 24).1,
      (moments B D hBD S T 20).2, (moments B D hBD S T 24).2⟩
