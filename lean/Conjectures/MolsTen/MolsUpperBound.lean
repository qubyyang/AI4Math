import Mathlib.Data.Fintype.EquivFin

theorem Conjectures.MolsTen.MolsUpperBound : (∀ n k : ℕ, 2 ≤ n → ∀ L : Fin k → Fin n → Fin n → Fin n, (∀ i, (∀ r c₁ c₂, L i r c₁ = L i r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, L i r₁ c = L i r₂ c → r₁ = r₂)) → (∀ i j, i ≠ j → ∀ r₁ c₁ r₂ c₂, L i r₁ c₁ = L i r₂ c₂ → L j r₁ c₁ = L j r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → k ≤ n - 1) := by
  intro n k hn L latin orth
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hba : b ≠ a := by
    intro h
    have : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  have matchCol (i : Fin k) : ∃ c, L i b c = L i a a := by
    have hinj : Function.Injective (L i b) := by
      intro c₁ c₂ h
      exact (latin i).1 b c₁ c₂ h
    exact Finite.surjective_of_injective hinj (L i a a)
  let f : Fin k → Fin n := fun i => Classical.choose (matchCol i)
  have hf (i : Fin k) : L i b (f i) = L i a a :=
    Classical.choose_spec (matchCol i)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hj : L j b (f i) = L j a a := by
      rw [hij, hf j]
    exact hba (orth i j hne b (f i) a a (hf i) hj).1
  have hmiss : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨i, hi⟩ := hs a
    have heq := hf i
    rw [hi] at heq
    exact hba ((latin i).2 b a a heq)
  have hlt := Fintype.card_lt_of_injective_not_surjective f hinj hmiss
  rw [Fintype.card_fin, Fintype.card_fin] at hlt
  omega
