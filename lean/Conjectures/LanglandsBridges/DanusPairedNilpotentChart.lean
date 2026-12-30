import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

theorem Conjectures.LanglandsBridges.DanusPairedNilpotentChart : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k],
      let F := fun z : k × k => (!![z.1*z.2,z.1^2;z.2^2,z.1*z.2] : Matrix (Fin 2) (Fin 2) k)
      Function.Injective F ∧ Set.range F = {A | A^2 = 0}) := by
  classical
  intro k _ _ _
  dsimp only
  have square_entry (A : Matrix (Fin 2) (Fin 2) k) (i j : Fin 2) :
      (A ^ 2) i j = A i 0 * A 0 j + A i 1 * A 1 j := by
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · intro z w h
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 0 1) h
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) k => A 1 0) h
    exact Prod.ext (CharTwo.sq_injective h01) (CharTwo.sq_injective h10)
  · apply Set.ext
    intro A
    change (∃ z : k × k,
        (!![z.1 * z.2, z.1 ^ 2; z.2 ^ 2, z.1 * z.2] : Matrix (Fin 2) (Fin 2) k) = A) ↔
      A ^ 2 = 0
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      apply Matrix.ext
      simp only [Fin.forall_fin_two, square_entry, Matrix.zero_apply]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change (x * y) * (x * y) + x ^ 2 * y ^ 2 = 0
        rw [← pow_two, mul_pow, CharTwo.add_self_eq_zero]
      · change (x * y) * x ^ 2 + x ^ 2 * (x * y) = 0
        rw [mul_comm (x ^ 2) (x * y), CharTwo.add_self_eq_zero]
      · change y ^ 2 * (x * y) + (x * y) * y ^ 2 = 0
        rw [mul_comm (x * y) (y ^ 2), CharTwo.add_self_eq_zero]
      · change y ^ 2 * x ^ 2 + (x * y) * (x * y) = 0
        rw [← pow_two, mul_pow, mul_comm (y ^ 2) (x ^ 2), CharTwo.add_self_eq_zero]
    · intro h
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (A 0 1) zero_lt_two
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (A 1 0) zero_lt_two
      have h00 : A 0 0 * A 0 0 + A 0 1 * A 1 0 = 0 := by
        simpa only [square_entry, Matrix.zero_apply] using
          congrArg (fun B : Matrix (Fin 2) (Fin 2) k => B 0 0) h
      have h11 : A 1 0 * A 0 1 + A 1 1 * A 1 1 = 0 := by
        simpa only [square_entry, Matrix.zero_apply] using
          congrArg (fun B : Matrix (Fin 2) (Fin 2) k => B 1 1) h
      have hxy : (x * y) * (x * y) = A 0 1 * A 1 0 := by
        rw [← pow_two, mul_pow, hx, hy]
      have e00 : x * y = A 0 0 :=
        CharTwo.mul_self_injective (hxy.trans (CharTwo.add_eq_zero.mp h00).symm)
      have e11 : x * y = A 1 1 :=
        CharTwo.mul_self_injective (hxy.trans
          ((mul_comm (A 0 1) (A 1 0)).trans (CharTwo.add_eq_zero.mp h11)))
      refine ⟨(x, y), Matrix.ext ?_⟩
      simp only [Fin.forall_fin_two]
      exact ⟨⟨e00, hx⟩, ⟨hy, e11⟩⟩
