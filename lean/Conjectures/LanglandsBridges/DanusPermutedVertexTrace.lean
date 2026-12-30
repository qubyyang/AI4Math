import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

theorem Conjectures.LanglandsBridges.DanusPermutedVertexTrace : (by
  classical
  exact
    ∀ (k I J : Type) [Field k] [Fintype I] [DecidableEq I] [Fintype J]
      (p : Equiv.Perm I) (M : Matrix (Finset I × J) (Finset I × J) k)
      (w : Finset I → k),
      (∀ S T i j, T ≠ S.map p.toEmbedding → M (T,i) (S,j) = 0) →
      (∑ x, w x.1 * M x x) ≠ 0 →
      ∃ S : Finset I, S.map p.toEmbedding = S ∧ w S ≠ 0 ∧
        Matrix.trace (M.submatrix (fun i => (S,i)) (fun j => (S,j))) ≠ 0) := by
  classical
  intro k I J _ _ _ _ p M w hSupport hNonzero
  have hBlocks : (∑ S : Finset I,
      w S * Matrix.trace (M.submatrix (fun i : J => (S, i)) (fun j : J => (S, j)))) ≠ 0 := by
    simpa only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
      Matrix.submatrix_apply, Finset.mul_sum] using hNonzero
  obtain ⟨S, _, hTerm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBlocks
  obtain ⟨hw, hTrace⟩ := mul_ne_zero_iff.mp hTerm
  refine ⟨S, ?_, hw, hTrace⟩
  by_contra hNotFixed
  apply hTrace
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Finset.sum_eq_zero (fun i _ => hSupport S S i i (fun h => hNotFixed h.symm))
