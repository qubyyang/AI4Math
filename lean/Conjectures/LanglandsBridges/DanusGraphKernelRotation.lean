import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Matrix.Basis

theorem Conjectures.LanglandsBridges.DanusGraphKernelRotation : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (σ : Equiv.Perm I)
      (A B : Matrix I I k),
      let τ := fun M : Matrix I I k => ∑ i, M i (σ i)
      let D := fun M : Matrix I I k => Matrix.of fun i j => M (σ.symm i) (σ.symm j)
      τ (B * D A) = τ (A * B) ∧
      ∀ C : Matrix I I k, (∀ M : Matrix I I k, τ (M * C) = τ (A * M)) → C = D A) := by
  classical
  intro k I _ _ σ A B
  let τ (M : Matrix I I k) : k := ∑ i, M i (σ i)
  let D : Matrix I I k := Matrix.of fun i j => A (σ.symm i) (σ.symm j)
  change τ (B * D) = τ (A * B) ∧
    ∀ C : Matrix I I k, (∀ M : Matrix I I k, τ (M * C) = τ (A * M)) → C = D
  have rotate (M : Matrix I I k) : τ (M * D) = τ (A * M) := by
    simp only [τ, D, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    calc
      (∑ i, ∑ j, M i j * A (σ.symm j) i) =
          ∑ i, ∑ j, A j i * M i (σ j) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Fintype.sum_equiv σ.symm (fun j => M i j * A (σ.symm j) i)
          (fun j => A j i * M i (σ j)) ?_
        intro j
        simpa only [Equiv.apply_symm_apply] using
          (mul_comm (M i j) (A (σ.symm j) i))
      _ = ∑ j, ∑ i, A j i * M i (σ j) := Finset.sum_comm
  have single_eval (X : Matrix I I k) (r s : I) :
      τ (Matrix.single r s (1 : k) * X) = X s (σ r) := by
    unfold τ
    rw [Fintype.sum_eq_single r]
    · simp only [Matrix.single_mul_apply_same, one_mul]
    · intro i hi
      exact Matrix.single_mul_apply_of_ne 1 r s i (σ i) hi X
  refine ⟨rotate B, ?_⟩
  intro C hC
  apply Matrix.ext
  intro i j
  let M : Matrix I I k := Matrix.single (σ.symm j) i 1
  have h := (hC M).trans (rotate M).symm
  simpa only [M, single_eval, Equiv.apply_symm_apply] using h
