import Mathlib

theorem Conjectures.MolsTen.TransposeOrthogonalityCertificate : (∀ (n : ℕ) (A B : Fin n → Fin n → Fin n), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) → (∀ i, Function.Bijective fun j => A j i) ∧ (∀ j, Function.Bijective fun i => A j i) ∧ (∀ i, Function.Bijective fun j => B j i) ∧ (∀ j, Function.Bijective fun i => B j i) ∧ Function.Injective (fun p : Fin n × Fin n => (A p.2 p.1, B p.2 p.1)) ∧ Function.Bijective (fun p : Fin n × Fin n => (A p.2 p.1, B p.2 p.1))) := by
  intro n A B hAr hAc hBr hBc hO
  have hO' : Function.Injective (fun p : Fin n × Fin n => (A p.2 p.1, B p.2 p.1)) := by
    intro p q h
    have h' : (p.2, p.1) = (q.2, q.1) := hO h
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  exact ⟨hAc, hAr, hBc, hBr, hO', Finite.injective_iff_bijective.mp hO'⟩
