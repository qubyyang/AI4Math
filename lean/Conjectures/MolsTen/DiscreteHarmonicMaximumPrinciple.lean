import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

theorem Conjectures.MolsTen.DiscreteHarmonicMaximumPrinciple : (∀ (n : ℕ) (w x : Fin n → ℝ) (M : ℝ), (∀ i, 0 < w i) → ∑ i, w i = 1 → (∀ i, x i ≤ M) → ∑ i, w i * x i = M → ∀ i, x i = M) := by
  intro n w x M hw hsum hx hmean i
  have hnonneg (j : Fin n) : 0 ≤ w j * (M - x j) :=
    mul_nonneg (le_of_lt (hw j)) (sub_nonneg.mpr (hx j))
  have hzero : (∑ j, w j * (M - x j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum, hmean, one_mul, sub_self]
  have hi : w i * (M - x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hzero i
      (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw i)))).symm
