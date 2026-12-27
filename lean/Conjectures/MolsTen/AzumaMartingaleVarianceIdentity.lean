import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

open scoped BigOperators

theorem Conjectures.MolsTen.AzumaMartingaleVarianceIdentity : (∀ (n m : ℕ) (p : Fin m → ℝ) (d : Fin n → Fin m → ℝ), (∀ i j, i ≠ j → ∑ x, p x * d i x * d j x = 0) → ∑ x, p x * (∑ i, d i x) ^ 2 = ∑ i, ∑ x, p x * (d i x) ^ 2) := by
  intro n m p d h
  calc
    (∑ x, p x * (∑ i, d i x) ^ 2) =
        ∑ x, ∑ i, ∑ j, p x * d i x * d j x := by
      simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ x, ∑ j, p x * d i x * d j x := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x, p x * d i x * d j x := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i, ∑ x, p x * (d i x) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        (∑ j, ∑ x, p x * d i x * d j x) = ∑ x, p x * d i x * d i x := by
          apply Finset.sum_eq_single i
          · intro j _ hji
            exact h i j (Ne.symm hji)
          · simp
        _ = ∑ x, p x * (d i x) ^ 2 := by
          simp_rw [pow_two, mul_assoc]
