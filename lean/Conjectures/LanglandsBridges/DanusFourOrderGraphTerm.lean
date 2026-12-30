import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusFourOrderGraphTerm : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W]
      (A B C : Module.End k V) (r : V →ₗ[k] W)
      (X Y : Bool → Module.End k V) (m : ℕ),
      let F := fun (a b : Bool) => ((if a then A else 0) + (if b then B else 0))^2 +
        (if a ∧ b then (4:k) • C else 0) + X a + Y b
      Module.finrank k (LinearMap.ker r) ≤ m →
      (∀ a b, r.comp (F a b) = 0) →
      Module.finrank k (LinearMap.range (A*B + B*A + (4:k) • C)) ≤ m) := by
  intro k V W _ _ _ _ _ _ A B C r X Y m F hdim hzero
  have hmixed :
      F true true - F true false - F false true + F false false =
        A * B + B * A + (4 : k) • C := by
    simp [F, pow_two, add_mul, mul_add] <;> abel
  have hrange : LinearMap.range (A * B + B * A + (4 : k) • C) ≤ LinearMap.ker r := by
    rw [LinearMap.range_le_ker_iff, ← hmixed]
    simp only [LinearMap.comp_add, LinearMap.comp_sub, hzero, sub_self, zero_add]
  exact (Submodule.finrank_mono hrange).trans hdim
