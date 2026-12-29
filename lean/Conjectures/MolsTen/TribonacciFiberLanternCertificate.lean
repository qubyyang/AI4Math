import Mathlib

theorem Conjectures.MolsTen.TribonacciFiberLanternCertificate : (∀ A B : Fin 10 → Fin 10 → Fin 10, Function.Bijective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 4 = 10 * S.card ^ 4 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 4 = 10 * T.card ^ 4) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 7 = 10 * S.card ^ 7 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 7 = 10 * T.card ^ 7)) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 13 = 10 * S.card ^ 13 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 13 = 10 * T.card ^ 13) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 24 = 10 * S.card ^ 24 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 24 = 10 * T.card ^ 24) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 44 = 10 * S.card ^ 44 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 44 = 10 * T.card ^ 44))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card))))) := by
  intro A B h S T
  have rect (U V : Finset (Fin 10)) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j ∈ U ∧ B i j ∈ V).card = U.card * V.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun p _ => (A p.1 p.2, B p.1 p.2))
    · intro p hp
      simpa using hp
    · intro p _ q _ hpq
      exact h.1 hpq
    · intro q hq
      obtain ⟨p, hp⟩ := h.2 q
      refine ⟨p, ?_, hp⟩
      rw [← hp] at hq
      simpa using hq
  have left (a : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        B i j = a ∧ A i j ∈ S).card = S.card := by
    simpa [and_comm] using rect S {a}
  have right (b : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j = b ∧ B i j ∈ T).card = T.card := by
    simpa using rect {b} T
  constructor
  · simp only [left, right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, and_self]
  · refine ⟨⟨rect S T, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [and_comm, Nat.mul_comm] using rect S T
    · simpa [Finset.card_compl] using rect Sᶜ Tᶜ
    · simpa [Finset.card_compl, and_comm, Nat.mul_comm] using rect Sᶜ Tᶜ
