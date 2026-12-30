import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.Minpoly.Basic

theorem Conjectures.LanglandsBridges.DanusSelfAdjointRoot : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I]
      (B D : Matrix I I k) (p : Polynomial k),
      D.transpose * B = B * D →
      minpoly k D ∣ p^2 - Polynomial.X →
      let C := Polynomial.aeval D p
      C * C = D ∧ C.transpose * B = B * C ∧
        ∀ M : Matrix I I k, Commute D M → Commute C M) := by
  intro k I _ _ _ B D p hB hdiv
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hdiv
    have hzero : Polynomial.aeval D (p ^ 2 - Polynomial.X) = 0 := by
      rw [hq, map_mul, minpoly.aeval, zero_mul]
    rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at hzero
    simpa only [pow_two] using hzero
  · have hsem : SemiconjBy B D D.transpose := hB.symm
    refine Polynomial.induction_on' (motive := fun q =>
      (Polynomial.aeval D q).transpose * B = B * Polynomial.aeval D q) p ?_ ?_
    · intro q r hq hr
      rw [Polynomial.aeval_add, Matrix.transpose_add, add_mul, mul_add, hq, hr]
    · intro n a
      have hpowers : B * D ^ n = D.transpose ^ n * B := hsem.pow_right n
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def a (D ^ n), Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_pow, hpowers]
  · intro M hM
    refine Polynomial.induction_on' (motive := fun q =>
      Commute (Polynomial.aeval D q) M) p ?_ ?_
    · intro q r hq hr
      rw [Polynomial.aeval_add]
      exact hq.add_left hr
    · intro n a
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_left a M).mul_left (hM.pow_left n)
