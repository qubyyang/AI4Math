import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

open scoped BigOperators

theorem Conjectures.MolsTen.ChebyshevSumInequality : (∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b → (∑ i : Fin n, a i) * (∑ i : Fin n, b i) ≤ (n : ℝ) * ∑ i : Fin n, a i * b i) := by
  intro n a b ha hb
  simpa only [Fintype.card_fin] using (ha.monovary hb).sum_mul_sum_le_card_mul_sum
