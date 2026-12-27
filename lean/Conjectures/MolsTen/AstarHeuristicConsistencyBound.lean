import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

theorem Conjectures.MolsTen.AstarHeuristicConsistencyBound : (∀ (n : ℕ) (g h c : ℕ → ℝ), (∀ i, g (i + 1) = g i + c i) → (∀ i, h i ≤ c i + h (i + 1)) → (∀ i, g i + h i ≤ g (i + 1) + h (i + 1)) ∧ h 0 ≤ ∑ i ∈ Finset.range n, c i + h n) := by
  intro n g h c hg hh
  constructor
  · intro i
    rw [hg i, add_assoc]
    exact add_le_add (le_refl (g i)) (hh i)
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact ih.trans (add_le_add (le_refl _) (hh n))
