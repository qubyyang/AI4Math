import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-- The determinant step in the [classical descent manuscript](https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/07-classical-descent/paper.md):
transposition preserves the determinant, while negating an odd-dimensional matrix
reverses its sign. An alternating matrix therefore has zero determinant. -/
theorem Conjectures.Langlands.OddAlternating : (by
  classical
  exact ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), Odd n → A.transpose = -A → A.det = 0) := by
  classical
  intro n A hn hA
  apply CharZero.eq_neg_self_iff.mp
  calc
    A.det = A.transpose.det := (Matrix.det_transpose A).symm
    _ = (-A).det := congrArg Matrix.det hA
    _ = -A.det := by
      rw [Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
