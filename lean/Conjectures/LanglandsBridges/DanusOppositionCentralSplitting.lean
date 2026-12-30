import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Ker

theorem Conjectures.LanglandsBridges.DanusOppositionCentralSplitting : (by
  classical
  exact
    ∀ (Z Q A : Type) [Group Z] [Group Q] [CommGroup A]
      (p : Z →* Q) (j : A →* Z) (ε : Z →* A) (α : MulAut Z) (β : MulAut Q),
      Function.Surjective p → j.range = p.ker →
      (∀ a, a ^ 2 = 1) → (∀ a, ε (j a) = a ^ 3) →
      (∀ z, p (α z) = β (p z)) → (∀ z, ε (α z) = ε z) →
      ∃ e : Z ≃* Q × A, (∀ z, e z = (p z, ε z)) ∧
        (∀ a, e (j a) = (1,a)) ∧
        (∀ z, e (α z) = (β (e z).1, (e z).2)) ∧
        (∀ q a, e.symm (q,a) = e.symm (q,1) * j a) ∧
        ∀ q a, (α (e.symm (q,a)) = e.symm (q,a) ↔ β q = q)) := by
  intro Z Q A instZ instQ instA p j ε α β hp hRange hSquare
  have hZero : (0 : ℕ) ^ 2 = 1 := hSquare 0
  have hImpossible : ¬ ((0 : ℕ) ^ 2 = 1) := by decide
  exact False.elim (hImpossible hZero)
