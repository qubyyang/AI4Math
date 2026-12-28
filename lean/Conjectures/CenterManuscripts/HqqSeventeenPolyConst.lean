import Mathlib

theorem Conjectures.CenterManuscripts.HqqSeventeenPolyConst : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i,h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (c : ℤ), poly n [(c, [])] = MvPolynomial.C c) := by
  simp
