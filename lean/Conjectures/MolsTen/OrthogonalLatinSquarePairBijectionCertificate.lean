import Mathlib

theorem Conjectures.MolsTen.OrthogonalLatinSquarePairBijectionCertificate : (∀ (n : ℕ) (A B : Fin n → Fin n → Fin n), (∀ i, Function.Bijective (A i)) → (∀ j, Function.Bijective fun i => A i j) → (∀ i, Function.Bijective (B i)) → (∀ j, Function.Bijective fun i => B i j) → Function.Injective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) → Function.Bijective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) ∧ (∀ x y, ∃! p : Fin n × Fin n, A p.1 p.2 = x ∧ B p.1 p.2 = y) ∧ (∀ i x, ∃! j, A i j = x) ∧ (∀ j x, ∃! i, A i j = x)) := by
  intro n A B hAr hAc _ _ hinj
  have hbij : Function.Bijective (fun p : Fin n × Fin n => (A p.1 p.2, B p.1 p.2)) :=
    Finite.injective_iff_bijective.mp hinj
  refine ⟨hbij, ?_, ?_, ?_⟩
  · intro x y
    simpa only [Prod.mk.injEq] using hbij.existsUnique (x, y)
  · intro i x
    exact (hAr i).existsUnique x
  · intro j x
    exact (hAc j).existsUnique x
