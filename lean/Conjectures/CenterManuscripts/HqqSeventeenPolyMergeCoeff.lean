import Mathlib

theorem Conjectures.CenterManuscripts.HqqSeventeenPolyMergeCoeff : (let C := List (ℤ × List ℕ); let poly : (n : ℕ) → C → MvPolynomial (Fin n) ℤ := fun n p => (p.map fun t => MvPolynomial.C t.1 * (t.2.map fun i => if h : i < n then (MvPolynomial.X (⟨i, h⟩ : Fin n) : MvPolynomial (Fin n) ℤ) else 0).prod).sum; ∀ (n : ℕ) (a b : ℤ) (l : List ℕ) (p : C), poly n ((a, l) :: (b, l) :: p) = poly n ((a + b, l) :: p)) := by
  dsimp only
  intro n a b l p
  simp [add_mul, add_assoc]
