import Mathlib

theorem Conjectures.MolsTen.SymbolPermutationOrthogonalityCertificate : (∀ (n : ℕ) (A B : Fin n → Fin n → Fin n) (σ τ : Fin n → Fin n), Function.Bijective σ → Function.Bijective τ → (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) → (∀ i, Function.Bijective fun j => σ (A i j)) ∧ (∀ j, Function.Bijective fun i => σ (A i j)) ∧ (∀ i, Function.Bijective fun j => τ (B i j)) ∧ (∀ j, Function.Bijective fun i => τ (B i j)) ∧ Function.Injective (fun p : Fin n × Fin n => (σ (A p.1 p.2), τ (B p.1 p.2))) ∧ Function.Bijective (fun p : Fin n × Fin n => (σ (A p.1 p.2), τ (B p.1 p.2)))) := by
  intro n A B σ τ hσ hτ hAr hAc hBr hBc hAB
  have hinj : Function.Injective (fun p : Fin n × Fin n => (σ (A p.1 p.2), τ (B p.1 p.2))) := by
    intro p q h
    exact hAB (Prod.ext (hσ.1 (congrArg Prod.fst h)) (hτ.1 (congrArg Prod.snd h)))
  exact ⟨fun i => hσ.comp (hAr i),
         fun j => hσ.comp (hAc j),
         fun i => hτ.comp (hBr i),
         fun j => hτ.comp (hBc j),
         hinj,
         Finite.injective_iff_bijective.mp hinj⟩
