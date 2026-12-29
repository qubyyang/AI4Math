import Mathlib

theorem Conjectures.MolsTen.BellPartitionMomentTapestryCertificate : (∀ A B : Fin 10 → Fin 10 → Fin 10, Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 1 = 10 * S.card ^ 1 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 1 = 10 * T.card ^ 1) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 2 = 10 * S.card ^ 2 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 2 = 10 * T.card ^ 2) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 5 = 10 * S.card ^ 5 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 5 = 10 * T.card ^ 5) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 15 = 10 * S.card ^ 15 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 15 = 10 * T.card ^ 15) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 52 = 10 * S.card ^ 52 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 52 = 10 * T.card ^ 52) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 203 = 10 * S.card ^ 203 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 203 = 10 * T.card ^ 203) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 877 = 10 * S.card ^ 877 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 877 = 10 * T.card ^ 877)) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) := by
  intro A B h S T
  have hs := (Finite.injective_iff_bijective.mp h).surjective
  have rect (U V : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j ∈ U ∧ B i j ∈ V).card = U.card * V.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => (A p.1 p.2, B p.1 p.2)) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simpa using hp
    · intro p _ q _ he
      exact h he
    · intro q hq
      obtain ⟨p, rfl⟩ := hs q
      refine ⟨p, ?_, rfl⟩
      simpa using hq
  have left (a : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        B i j = a ∧ A i j ∈ S).card = S.card := by
    simpa [and_comm] using rect S {a}
  have right (b : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j = b ∧ B i j ∈ T).card = T.card := by
    simpa using rect {b} T
  refine ⟨?_, rect S T, ?_⟩
  · simp only [left, right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, and_self]
  · simpa [and_comm, Nat.mul_comm] using rect S T
