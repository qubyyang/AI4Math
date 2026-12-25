import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

theorem Conjectures.PaperProblems.GiugaPrescribedSmallValues : (∀ n : ℕ, n ∈ ({2, 3, 5, 7, 11, 13, 17, 41, 59} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  have cover : ∀ k ∈ ({2, 3, 5, 7, 11, 13, 17, 41, 59} : Finset ℕ),
      k ∈ ({2, 3, 5} : Finset ℕ) ∨
      k ∈ ({2, 3, 11, 13} : Finset ℕ) ∨
      k ∈ ({2, 3, 7, 41} : Finset ℕ) ∨
      k ∈ ({2, 3, 11, 17, 59} : Finset ℕ) := by decide
  rcases cover n hn with h | h | h | h
  · refine ⟨{2, 3, 5}, 1, by decide, by decide, ?_, h⟩
    norm_num [Finset.sum_insert, Finset.prod_insert]
  · refine ⟨{2, 3, 11, 13}, 1, by decide, by decide, ?_, h⟩
    norm_num [Finset.sum_insert, Finset.prod_insert]
  · refine ⟨{2, 3, 7, 41}, 1, by decide, by decide, ?_, h⟩
    norm_num [Finset.sum_insert, Finset.prod_insert]
  · refine ⟨{2, 3, 11, 17, 59}, 1, by decide, by decide, ?_, h⟩
    norm_num [Finset.sum_insert, Finset.prod_insert]
