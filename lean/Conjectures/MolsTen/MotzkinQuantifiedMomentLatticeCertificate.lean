import Mathlib

theorem Conjectures.MolsTen.MotzkinQuantifiedMomentLatticeCertificate : (∀ A B : Fin 10 → Fin 10 → Fin 10, Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, (∀ k ∈ ({2, 4, 9, 21, 51, 127, 323} : Finset ℕ), (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ k = 10 * S.card ^ k ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ k = 10 * T.card ^ k)) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) := by
  intro A B h S T
  have hs := (Finite.injective_iff_bijective.mp h).surjective
  have rect (U V : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j ∈ U ∧ B i j ∈ V).card = U.card * V.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (A p.1 p.2, B p.1 p.2))
    · intro p hp
      simpa using hp
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, hp⟩ := hs q
      refine ⟨p, ?_, hp⟩
      rw [← hp] at hq
      simpa using hq
  have rect' (U V : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        B i j ∈ V ∧ A i j ∈ U).card = V.card * U.card := by
    simpa only [and_comm, Nat.mul_comm] using rect U V
  refine ⟨?_, rect S T, rect' S T⟩
  intro k _
  have ha (a : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        B i j = a ∧ A i j ∈ S).card = S.card := by
    simpa using rect' S {a}
  have hb (b : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j = b ∧ B i j ∈ T).card = T.card := by
    simpa using rect {b} T
  simp [ha, hb]
