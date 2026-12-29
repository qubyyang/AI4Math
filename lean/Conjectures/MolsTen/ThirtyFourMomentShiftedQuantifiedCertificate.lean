import Mathlib

theorem Conjectures.MolsTen.ThirtyFourMomentShiftedQuantifiedCertificate : (∀ A B : Fin 10 → Fin 10 → Fin 10, Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, (∀ k ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149} : Finset ℕ), ∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ k = 10 * S.card ^ k ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ k = 10 * T.card ^ k) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) := by
  intro A B hinj S T
  have hsurj := (Finite.injective_iff_bijective.mp hinj).2
  have rect (U V : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j ∈ U ∧ B i j ∈ V).card = U.card * V.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (A p.1 p.2, B p.1 p.2))
    · rintro ⟨i, j⟩ hp
      simpa using hp
    · intro p _ q _ he
      exact hinj he
    · intro q hq
      obtain ⟨p, rfl⟩ := hsurj q
      refine ⟨p, ?_, rfl⟩
      rcases p with ⟨i, j⟩
      simpa using hq
  refine ⟨?_, rect S T, ?_⟩
  · intro k _
    constructor
    · have hf (a : Fin 10) :
          (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
            B i j = a ∧ A i j ∈ S).card = S.card := by
        simpa [and_comm] using rect S {a}
      simp_rw [hf]
      simp
    · have hf (b : Fin 10) :
          (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
            A i j = b ∧ B i j ∈ T).card = T.card := by
        simpa using rect {b} T
      simp_rw [hf]
      simp
  · simpa [and_comm, Nat.mul_comm] using rect S T
