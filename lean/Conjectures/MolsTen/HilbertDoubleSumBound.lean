import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem Conjectures.MolsTen.HilbertDoubleSumBound : (∀ (m n : ℕ) (a : Fin m → ℝ) (b : Fin n → ℝ), ∑ i, ∑ j, |a i| * |b j| / ((i : ℝ) + (j : ℝ) + 2) ≤ (1 / 4) * ((∑ i, |a i| / ((i : ℝ) + 1)) * (∑ j, |b j|) + (∑ i, |a i|) * (∑ j, |b j| / ((j : ℝ) + 1)))) := by
  intro m n a b
  have kernel (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      1 / (x + y) ≤ (1 / 4) * (1 / x + 1 / y) := by
    rw [show (1 / 4 : ℝ) * (1 / x + 1 / y) = (x + y) / (4 * x * y) by
      field_simp [ne_of_gt hx, ne_of_gt hy] <;> ring]
    apply (div_le_div_iff₀ (add_pos hx hy) (by positivity)).2
    nlinarith [sq_nonneg (x - y)]
  calc
    (∑ i, ∑ j, |a i| * |b j| / ((i : ℝ) + (j : ℝ) + 2)) ≤
        ∑ i, ∑ j, (1 / 4 : ℝ) *
          (|a i| / ((i : ℝ) + 1) * |b j| + |a i| * (|b j| / ((j : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := kernel ((i : ℝ) + 1) ((j : ℝ) + 1) (by positivity) (by positivity)
      rw [show (i : ℝ) + (j : ℝ) + 2 = ((i : ℝ) + 1) + ((j : ℝ) + 1) by ring]
      calc
        _ = (|a i| * |b j|) * (1 / (((i : ℝ) + 1) + ((j : ℝ) + 1))) := by
          simp only [div_eq_mul_inv, one_mul]
        _ ≤ (|a i| * |b j|) *
            ((1 / 4) * (1 / ((i : ℝ) + 1) + 1 / ((j : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by
          simp only [div_eq_mul_inv]
          ring
    _ = _ := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
