import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring.Basic

theorem Conjectures.LanglandsBridges.DanusCubicWeightHessian : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I]
      (a b c : k) (σ : Equiv.Perm I) (d : I → k)
      (H : Matrix (Fin 3 ⊕ I) (Fin 3 ⊕ I) k),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → (∀ i, d i ≠ 0) →
      (∀ i, H (.inl i) ∘ Sum.inl = (!![0,a,b;a,0,c;b,c,0] : Matrix (Fin 3) (Fin 3) k) i) →
      (∀ i j, H (.inl i) (.inr j) = 0) → (∀ i j, H (.inr i) (.inl j) = 0) →
      (∀ i j, H (.inr i) (.inr j) = if σ i = j then d i else 0) →
      IsUnit H.det) := by
  intro k I _ _ _ _ a b c σ d H ha hb hc hd h₁₁ h₁₂ h₂₁ h₂₂
  let A : Matrix (Fin 3) (Fin 3) k := !![0, a, b; a, 0, c; b, c, 0]
  let D : Matrix I I k := Matrix.of fun i j => if σ i = j then d i else 0
  have hH : H = Matrix.fromBlocks A 0 0 D := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · simpa only [Matrix.fromBlocks_apply₁₁, A, Function.comp_apply] using
        congrFun (h₁₁ i) j
    · simpa only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using h₁₂ i j
    · simpa only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using h₂₁ i j
    · simpa only [Matrix.fromBlocks_apply₂₂, D, Matrix.of_apply] using h₂₂ i j
  have hA : A.det = 2 * a * b * c := by
    rw [Matrix.det_fin_three]
    simp [A] <;> ring
  have hA_ne : A.det ≠ 0 := by
    rw [hA]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hc
  have hD : D.submatrix id σ = Matrix.diagonal d := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, id_eq, D, Matrix.of_apply, Matrix.diagonal_apply,
      Equiv.apply_eq_iff_eq]
  have hDiagonal_ne : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hD_ne : D.det ≠ 0 := by
    intro h
    apply hDiagonal_ne
    rw [← hD, Matrix.det_permute', h, mul_zero]
  rw [hH, Matrix.det_fromBlocks_zero₂₁]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hA_ne hD_ne)
