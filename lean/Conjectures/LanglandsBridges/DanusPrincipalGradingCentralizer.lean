import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul

theorem Conjectures.LanglandsBridges.DanusPrincipalGradingCentralizer : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n : ℕ) (d : Fin (n+1) → k)
      (A F : Matrix (Fin (n+1)) (Fin (n+1)) k),
      Function.Injective d →
      (∀ i : Fin n, F i.succ i.castSucc ≠ 0) →
      Commute A (Matrix.diagonal d) → Commute A F →
      ∃ c : k, A = c • (1 : Matrix (Fin (n+1)) (Fin (n+1)) k)) := by
  classical
  intro k _ n d A F hd hLower hD hF
  have hOff (i j : Fin (n + 1)) (hij : i ≠ j) : A i j = 0 := by
    have hEntry : (A * Matrix.diagonal d) i j = (Matrix.diagonal d * A) i j :=
      congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k => M i j) hD.eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d i) (A i j)] at hEntry
    by_cases hzero : A i j = 0
    · exact hzero
    · exact (hij (hd (mul_left_cancel₀ hzero hEntry).symm)).elim
  have hA : A = Matrix.diagonal (fun i => A i i) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      exact (Matrix.diagonal_apply_eq (fun x => A x x) i).symm
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact hOff i j hij
  have hStep (i : Fin n) : A i.succ i.succ = A i.castSucc i.castSucc := by
    have hEntry : (A * F) i.succ i.castSucc = (F * A) i.succ i.castSucc :=
      congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) k => M i.succ i.castSucc) hF.eq
    rw [hA, Matrix.diagonal_mul, Matrix.mul_diagonal] at hEntry
    exact mul_right_cancel₀ (hLower i) (hEntry.trans (mul_comm _ _))
  have hConst (i : Fin (n + 1)) : A i i = A 0 0 :=
    Fin.induction (motive := fun j => A j j = A 0 0) rfl
      (fun j ih => (hStep j).trans ih) i
  refine ⟨A 0 0, Matrix.ext ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hConst i
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    exact hOff i j hij
