import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreBrunTitchmarshSwitchedTripleUpperTransfer : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (P : ℕ → Prop) (w : ℕ → ℝ) (L U : ℝ),
  (∀ n ∈ A, 0 ≤ w n ∧ w n ≤ 1) →
  L ≤ (∑ n ∈ A, w n) →
  (∑ n ∈ A.filter (fun n : ℕ => ¬ P n), w n) ≤ U →
  L - U ≤ ((A.filter P).card : ℝ)) := by
  classical
  intro A P w L U hw hL hU
  have hsplit :
      (∑ n ∈ A.filter P, w n) + (∑ n ∈ A.filter (fun n : ℕ => ¬ P n), w n) =
      ∑ n ∈ A, w n :=
    Finset.sum_filter_add_sum_filter_not A P w
  have hcard :
      (∑ n ∈ A.filter P, w n) ≤ ((A.filter P).card : ℝ) := by
    calc ∑ n ∈ A.filter P, w n
        ≤ ∑ _n ∈ A.filter P, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => (hw n (Finset.mem_filter.mp hn).1).2
      _ = ((A.filter P).card : ℝ) := by simp
  have hU' : (∑ n ∈ A.filter (fun n : ℕ => ¬ P n), w n) ≤ U := by convert hU
  have hgoal : L - U ≤ ((A.filter P).card : ℝ) := by linarith
  convert hgoal
