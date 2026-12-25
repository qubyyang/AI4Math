import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

theorem Conjectures.PaperProblems.GiugaPrescribedEightFactorValues : (∀ n : ℕ, n ∈ ({47137, 28282147, 3892535183, 47059, 2259696349, 110725121051, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ) → ∃ (S : Finset ℕ) (v : ℕ), 0 < v ∧ (∀ x ∈ S, 1 < x) ∧ (∑ x ∈ S, (x : ℚ)⁻¹) - (∏ x ∈ S, (x : ℚ))⁻¹ = (v : ℚ) ∧ n ∈ S) := by
  intro n hn
  let A : Finset ℕ := {2, 3, 11, 23, 31, 47137, 28282147, 3892535183}
  let B : Finset ℕ := {2, 3, 11, 23, 31, 47059, 2259696349, 110725121051}
  let C : Finset ℕ := {2, 3, 7, 43, 1831, 138683, 2861051, 1456230512169437}
  have cover : ∀ m ∈ ({47137, 28282147, 3892535183, 47059, 2259696349,
      110725121051, 1831, 138683, 2861051, 1456230512169437} : Finset ℕ),
      m ∈ A ∨ m ∈ B ∨ m ∈ C := by
    unfold A B C
    decide
  rcases cover n hn with h | h | h
  · refine ⟨A, 1, by decide, ?_, ?_, h⟩
    · unfold A
      decide
    · norm_num [A, Finset.sum_insert, Finset.prod_insert]
  · refine ⟨B, 1, by decide, ?_, ?_, h⟩
    · unfold B
      decide
    · norm_num [B, Finset.sum_insert, Finset.prod_insert]
  · refine ⟨C, 1, by decide, ?_, ?_, h⟩
    · unfold C
      decide
    · norm_num [C, Finset.sum_insert, Finset.prod_insert]
