import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreTrilinearTypeI3ModulusSplitBound : (letI := Classical.propDecidable;
∀ (Q : Finset ℕ) (lam E : ℕ → ℝ),
  (∀ q ∈ Q, 1 ≤ q ∧ |lam q| ≤ (∑ d ∈ q.divisors, (d.divisors.card : ℝ))) →
  |∑ q ∈ Q, lam q * E q| ^ 2 ≤
    (∑ q ∈ Q, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2) *
      (∑ q ∈ Q, (E q) ^ 2)) := by
  intro Q lam E hlam
  have h1 : |∑ q ∈ Q, lam q * E q| ≤ ∑ q ∈ Q, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) * |E q| := by
    calc |∑ q ∈ Q, lam q * E q|
        ≤ ∑ q ∈ Q, |lam q * E q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ Q, |lam q| * |E q| := by
          refine Finset.sum_congr rfl fun q _ => abs_mul _ _
      _ ≤ ∑ q ∈ Q, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) * |E q| := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact mul_le_mul_of_nonneg_right (hlam q hq).2 (abs_nonneg _)
  have h2 : |∑ q ∈ Q, lam q * E q| ^ 2 ≤
      (∑ q ∈ Q, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) * |E q|) ^ 2 := by
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Q
    (fun q => ∑ d ∈ q.divisors, (d.divisors.card : ℝ))
    (fun q => |E q|)
  have hE : (∑ q ∈ Q, |E q| ^ 2) = ∑ q ∈ Q, (E q) ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => sq_abs _
  rw [hE] at hcs
  exact le_trans h2 hcs
