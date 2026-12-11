import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreGreavesTruncatedWeightComparison : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (w_G w_R : ℕ → ℝ) (Δ : ℝ),
  0 ≤ Δ →
  (∀ n ∈ A, (n.primeFactors.card ≤ 2 → w_G n ≤ 1) ∧ (3 ≤ n.primeFactors.card → w_G n ≤ 0)) →
  (∑ n ∈ A, w_R n) + Δ ≤ (∑ n ∈ A, w_G n) →
  (∑ n ∈ A, w_R n) + Δ ≤ ((A.filter (fun n : ℕ => n.primeFactors.card ≤ 2)).card : ℝ)) := by
  intro A w_G w_R Δ _hΔ hw hsum
  refine le_trans hsum ?_
  have h1 : (∑ n ∈ A, w_G n) ≤ ∑ n ∈ A, (if n.primeFactors.card ≤ 2 then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases h : n.primeFactors.card ≤ 2
    · simp only [h, ↓reduceIte]; exact (hw n hn).1 h
    · simp only [h, ↓reduceIte]; exact (hw n hn).2 (by omega)
  have h2 : (∑ n ∈ A, (if n.primeFactors.card ≤ 2 then (1 : ℝ) else 0)) =
      ((A.filter (fun n : ℕ => n.primeFactors.card ≤ 2)).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [← h2]
  exact h1
