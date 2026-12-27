import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem Conjectures.MolsTen.EffectiveResistanceEnergyIdentity : (∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (φ : Fin n → ℝ), (∀ i j, w i j = w j i) → ∑ i, φ i * (∑ j, w i j * (φ i - φ j)) = (1 / 2) * ∑ i, ∑ j, w i j * (φ i - φ j) ^ 2) := by
  intro n w φ hw
  let f (i j : Fin n) := φ i * (w i j * (φ i - φ j))
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j :=
    Finset.sum_comm (f := fun i j => f j i)
  calc
    (∑ i, φ i * (∑ j, w i j * (φ i - φ j))) = ∑ i, ∑ j, f i j := by
      simp only [f, Finset.mul_sum]
    _ = (1 / 2) * ((∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i) := by
      rw [hswap]
      ring
    _ = (1 / 2) * ∑ i, ∑ j, (f i j + f j i) := by
      simp only [Finset.sum_add_distrib]
    _ = (1 / 2) * ∑ i, ∑ j, w i j * (φ i - φ j) ^ 2 := by
      apply congrArg (fun x : ℝ => (1 / 2) * x)
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      rw [hw j i]
      ring
