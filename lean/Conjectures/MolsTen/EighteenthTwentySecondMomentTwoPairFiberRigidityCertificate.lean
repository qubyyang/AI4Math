import Mathlib

theorem Conjectures.MolsTen.EighteenthTwentySecondMomentTwoPairFiberRigidityCertificate : (∀ (A B C D : Fin 10 → Fin 10 → Fin 10), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → (∀ i, Function.Bijective (C i)) → (∀ j, Function.Bijective fun i => C i j) → (∀ i, Function.Bijective (D i)) → (∀ j, Function.Bijective fun i => D i j) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, C p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (B p.1 p.2, D p.1 p.2)) → Function.Injective (fun p : Fin 10 × Fin 10 => (C p.1 p.2, D p.1 p.2)) → (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∨ C p.1 p.2 ∈ T ∨ D p.1 p.2 ∈ U).card + (S.card * T.card + S.card * U.card + T.card * U.card) = 10 * (S.card + T.card + U.card) + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ C p.1 p.2 ∈ T ∧ D p.1 p.2 ∈ U).card) ∧ (∀ S T U : Finset _, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∉ S ∧ B p.1 p.2 ∉ T ∧ C p.1 p.2 ∉ U).card + (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 ∈ S ∧ B p.1 p.2 ∈ T ∧ C p.1 p.2 ∈ U).card + 10 * (S.card + T.card + U.card) = 100 + (S.card * T.card + S.card * U.card + T.card * U.card)) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 18) = 10 * T.card ^ 18 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => A p.1 p.2 = a ∧ C p.1 p.2 ∈ T).card ^ 22) = 10 * T.card ^ 22 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 18) = 10 * S.card ^ 18 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => C p.1 p.2 = b ∧ A p.1 p.2 ∈ S).card ^ 22) = 10 * S.card ^ 22) ∧ (∀ S T : Finset _, (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 18) = 10 * T.card ^ 18 ∧ (∑ a : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => B p.1 p.2 = a ∧ D p.1 p.2 ∈ T).card ^ 22) = 10 * T.card ^ 22 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 18) = 10 * S.card ^ 18 ∧ (∑ b : Fin 10, (Finset.univ.filter fun p : Fin 10 × Fin 10 => D p.1 p.2 = b ∧ B p.1 p.2 ∈ S).card ^ 22) = 10 * S.card ^ 22)) := by
  intro A B C D _ _ _ _ _ _ _ _ hAB hAC hAD hBC hBD hCD
  have pair (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (S T : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T).card =
        S.card * T.card := by
    let f := fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)
    have hf : Function.Bijective f := Finite.injective_iff_bijective.mp h
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => f p)
    · intro p hp
      simpa [f] using hp
    · intro p _ q _ e
      exact h e
    · intro q hq
      obtain ⟨p, rfl⟩ := hf.2 q
      exact ⟨p, by simpa [f] using hq, rfl⟩
  have flip (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2))) :
      Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, X p.1 p.2)) := by
    intro p q e
    apply h
    exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have single (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (S : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S).card = 10 * S.card := by
    simpa [Nat.mul_comm] using pair X Y h S Finset.univ
  have triple (X Y Z : Fin 10 → Fin 10 → Fin 10)
      (hXY : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (hXZ : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Z p.1 p.2)))
      (hYZ : Function.Injective (fun p : Fin 10 × Fin 10 => (Y p.1 p.2, Z p.1 p.2)))
      (S T U : Finset (Fin 10)) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S ∨ Y p.1 p.2 ∈ T ∨ Z p.1 p.2 ∈ U).card +
        (S.card * T.card + S.card * U.card + T.card * U.card) =
      10 * (S.card + T.card + U.card) +
        (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 ∈ S ∧ Y p.1 p.2 ∈ T ∧ Z p.1 p.2 ∈ U).card := by
    rw [← pair X Y hXY S T, ← pair X Z hXZ S U, ← pair Y Z hYZ T U,
      Nat.mul_add, Nat.mul_add, ← single X Y hXY S, ← single Y Z hYZ T,
      ← single Z Y (flip Y Z hYZ) U]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hx : X p.1 p.2 ∈ S <;> by_cases hy : Y p.1 p.2 ∈ T <;>
      by_cases hz : Z p.1 p.2 ∈ U <;> simp [hx, hy, hz]
  have fiber (X Y : Fin 10 → Fin 10 → Fin 10)
      (h : Function.Injective (fun p : Fin 10 × Fin 10 => (X p.1 p.2, Y p.1 p.2)))
      (T : Finset (Fin 10)) (a : Fin 10) :
      (Finset.univ.filter fun p : Fin 10 × Fin 10 => X p.1 p.2 = a ∧ Y p.1 p.2 ∈ T).card =
        T.card := by
    simpa using pair X Y h {a} T
  refine ⟨triple A C D hAC hAD hCD, ?_, ?_, ?_⟩
  · intro S T U
    have ht := triple A B C hAB hAC hBC S T U
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 10 × Fin 10)))
      (fun p => A p.1 p.2 ∈ S ∨ B p.1 p.2 ∈ T ∨ C p.1 p.2 ∈ U)
    simp only [not_or, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  · intro S T
    simp [fiber A C hAC, fiber C A (flip A C hAC)]
  · intro S T
    simp [fiber B D hBD, fiber D B (flip B D hBD)]
