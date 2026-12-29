import Mathlib

theorem Conjectures.MolsTen.SableOrchardCertificate : (∀ A B : Fin 10 → Fin 10 → Fin 10, (((∀ i, Function.Bijective (A i)) ∧ (∀ j, Function.Bijective fun i => A i j)) ∧ ((∀ i, Function.Injective (B i)) ∧ (∀ j, Function.Surjective fun i => B i j))) → Function.Injective (fun p : Fin 10 × Fin 10 => (A p.1 p.2, B p.1 p.2)) → ∀ S T : Finset _, ((((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 12 = 10 * S.card ^ 12 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 12 = 10 * T.card ^ 12) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 14 = 10 * S.card ^ 14 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 14 = 10 * T.card ^ 14) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 15 = 10 * S.card ^ 15 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 15 = 10 * T.card ^ 15))) ∧ ((∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 16 = 10 * S.card ^ 16 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 16 = 10 * T.card ^ 16) ∧ (∑ a, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j = a ∧ A i j ∈ S).card ^ 18 = 10 * S.card ^ 18 ∧ ∑ b, (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j = b ∧ B i j ∈ T).card ^ 18 = 10 * T.card ^ 18))) ∧ (((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∈ S ∧ B i j ∈ T).card = S.card * T.card ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∈ T ∧ A i j ∈ S).card = T.card * S.card) ∧ ((Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => A i j ∉ S ∧ B i j ∉ T).card = (10 - S.card) * (10 - T.card) ∧ (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) => B i j ∉ T ∧ A i j ∉ S).card = (10 - T.card) * (10 - S.card))))) := by
  intro A B _ hinj S T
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
      obtain ⟨⟨i, j⟩, he⟩ := hsurj q
      refine ⟨(i, j), ?_, he⟩
      rw [← he] at hq
      simpa using hq
  have hs (a : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        B i j = a ∧ A i j ∈ S).card = S.card := by
    simpa [and_comm] using rect S {a}
  have ht (b : Fin 10) :
      (Finset.univ.filter fun ((i, j) : Fin 10 × Fin 10) =>
        A i j = b ∧ B i j ∈ T).card = T.card := by
    simpa using rect {b} T
  constructor
  · simp [hs, ht, Finset.sum_const]
  · refine ⟨⟨rect S T, ?_⟩, ?_, ?_⟩
    · simpa [and_comm, Nat.mul_comm] using rect S T
    · simpa [Finset.card_compl] using rect Sᶜ Tᶜ
    · simpa [Finset.card_compl, and_comm, Nat.mul_comm] using rect Sᶜ Tᶜ
