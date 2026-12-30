import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

theorem Conjectures.LanglandsBridges.DanusClockShiftCentralizer : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (z : k), z^3 = 1 → z ≠ 1 →
      let Q : Matrix (Fin 3) (Fin 3) k := !![1,0,0;0,z,0;0,0,z^2]
      let P : Matrix (Fin 3) (Fin 3) k := !![0,0,1;1,0,0;0,1,0]
      Q * P = z • (P * Q) ∧ Q^3 = 1 ∧ P^3 = 1 ∧
      (∀ M, (Commute M Q ∧ Commute M P) ↔ (∃ a : k, M = a • 1)) ∧
      (∀ M, Commute M Q → Commute M P → Matrix.trace M = 0 → M = 0)) := by
  classical
  intro k _ _ z hz hz1 Q P
  have hzMul : z * z ^ 2 = 1 := calc
    z * z ^ 2 = z ^ 2 * z := mul_comm _ _
    _ = z ^ 3 := (pow_succ z 2).symm
    _ = 1 := hz
  have hz0 : z ≠ 0 := by
    intro h
    simpa [h] using hzMul
  have hz21 : z ^ 2 ≠ 1 := by
    intro h
    exact hz1 (by simpa only [h, mul_one] using hzMul)
  have hz2z : z ^ 2 ≠ z := by
    intro h
    apply hz1
    apply mul_left_cancel₀ hz0
    simpa only [pow_two, mul_one] using h
  let d : Fin 3 → k := ![1, z, z ^ 2]
  have hQ : Q = Matrix.diagonal d :=
    (Matrix.diagonal_vec3 (1 : k) z (z ^ 2)).symm
  have hd : Function.Injective d := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exfalso
        simpa [d, Matrix.cons_val_two, hz1, hz21, hz2z,
          Ne.symm hz1, Ne.symm hz21, Ne.symm hz2z] using h
  have scalar_of_commute (M : Matrix (Fin 3) (Fin 3) k)
      (hMQ : Commute M Q) (hMP : Commute M P) : ∃ a : k, M = a • 1 := by
    have off_diag (i j : Fin 3) (hij : i ≠ j) : M i j = 0 := by
      have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) k => A i j) hMQ.eq
      change (M * Q) i j = (Q * M) i j at h
      rw [hQ, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (d i) (M i j)] at h
      by_cases hzero : M i j = 0
      · exact hzero
      · have h' : d j = d i := mul_left_cancel₀ hzero h
        exact (hij (hd h').symm).elim
    have h10 : M 1 1 = M 0 0 := by
      simpa [P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two] using
        congrArg (fun A : Matrix (Fin 3) (Fin 3) k => A 1 0) hMP.eq
    have h21 : M 2 2 = M 1 1 := by
      simpa [P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two] using
        congrArg (fun A : Matrix (Fin 3) (Fin 3) k => A 2 1) hMP.eq
    refine ⟨M 0 0, Matrix.ext ?_⟩
    intro i j
    rw [Matrix.smul_apply]
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, smul_eq_mul, mul_one]
      fin_cases i
      · rfl
      · exact h10
      · exact h21.trans h10
    · rw [Matrix.one_apply_ne hij, smul_zero, off_diag i j hij]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [hQ, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [d, P, Matrix.cons_val_two, hzMul, ← pow_two z]
  · have hzz : (z ^ 2) ^ 3 = 1 := calc
      (z ^ 2) ^ 3 = z ^ (2 * 3) := (pow_mul z 2 3).symm
      _ = (z ^ 3) ^ 2 := pow_mul z 3 2
      _ = 1 := by rw [hz, one_pow]
    have hd3 : d ^ 3 = (1 : Fin 3 → k) := by
      funext i
      change d i ^ 3 = 1
      fin_cases i <;> simp [d, Matrix.cons_val_two, hz, hzz]
    rw [hQ, Matrix.diagonal_pow, hd3, Matrix.diagonal_one']
  · calc
      P ^ 3 = P ^ 2 * P := pow_succ P 2
      _ = 1 := by
        rw [pow_two, Matrix.one_fin_three]
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  · intro M
    constructor
    · intro h
      exact scalar_of_commute M h.1 h.2
    · intro h
      obtain ⟨a, rfl⟩ := h
      constructor <;>
        simp only [commute_iff_eq, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  · intro M hMQ hMP ht
    obtain ⟨a, rfl⟩ := scalar_of_commute M hMQ hMP
    have hprod : a * ((3 : ℕ) : k) = 0 := by
      simpa only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] using ht
    have hthree : ((3 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    have ha : a = 0 := (mul_eq_zero.mp hprod).resolve_right hthree
    simp [ha]
