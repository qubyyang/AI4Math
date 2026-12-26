import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem Conjectures.MolsTen.PriceEquation : (∀ (n : ℕ) (w z z' : Fin n → ℝ), ∑ i, w i ≠ 0 → (∑ i, w i) * ((∑ i, w i * z' i) / (∑ i, w i) - (∑ i, z i) / n) = ((∑ i, w i * z i) - (∑ i, w i) * ((∑ i, z i) / n)) + ∑ i, w i * (z' i - z i)) := by
  intro n w z z' hw
  rw [mul_sub, mul_div_cancel₀ _ hw]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
