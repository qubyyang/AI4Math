import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusDihedralHyperspecialTwist : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (e : k), e^3 = 1 → e ≠ 1 →
      let D : Matrix (Fin 2) (Fin 2) k := !![e,0;0,e^2]
      let S : Matrix (Fin 2) (Fin 2) k := !![0,1;1,0]
      ∀ a b : k, ((∃ T : Matrix (Fin 2) (Fin 2) k, IsUnit T ∧
          T * D = a • (D * T) ∧ T * S = b • (S * T)) ↔
        (a = 1 ∧ (b = 1 ∨ b = -1)))) := by
  classical
  intro k _ _ e he hne D S a b
  have htrace : Matrix.trace D = (-1 : k) := by
    have hfactor : (e - 1) * (e + e ^ 2 + 1) = 0 := by
      calc
        (e - 1) * (e + e ^ 2 + 1) = e ^ 3 - 1 := by ring
        _ = 0 := by rw [he, sub_self]
    have hsum : e + e ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left (fun h => hne (sub_eq_zero.mp h))
    calc
      Matrix.trace D = e + e ^ 2 := by
        simp [D, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply]
      _ = -1 := add_eq_zero_iff_eq_neg.mp hsum
  constructor
  · rintro ⟨T, hT, hD, hS⟩
    rcases hT with ⟨u, rfl⟩
    change u.val * D = a • (D * u.val) at hD
    change u.val * S = b • (S * u.val) at hS
    have hconj : u.val * D * u.inv = a • D := by
      rw [hD, Matrix.smul_mul, mul_assoc D u.val u.inv, u.val_inv, mul_one]
    have htrace_twist : Matrix.trace D = a • Matrix.trace D := by
      calc
        Matrix.trace D = Matrix.trace (u.val * D * u.inv) :=
          (Matrix.trace_units_conj u D).symm
        _ = a • Matrix.trace D := by rw [hconj, Matrix.trace_smul]
    have ha : a = 1 := by
      simpa only [htrace, smul_eq_mul, mul_neg, mul_one, neg_inj] using htrace_twist.symm
    have hSS : S * S = 1 := by
      simp [S, Matrix.mul_fin_two, Matrix.one_fin_two]
    have hbT : u.val = (b * b) • u.val := by
      calc
        u.val = u.val * (S * S) := by rw [hSS, mul_one]
        _ = (u.val * S) * S := (mul_assoc _ _ _).symm
        _ = (b * b) • u.val := by
          rw [hS, Matrix.smul_mul, mul_assoc S u.val S, hS, Matrix.mul_smul,
            smul_smul, ← mul_assoc S S u.val, hSS, one_mul]
    have hbI : (b * b) • (1 : Matrix (Fin 2) (Fin 2) k) = 1 := by
      simpa only [Matrix.smul_mul, u.val_inv] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M * u.inv) hbT.symm
    have hb : b * b = 1 := by
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hbI
    have hfactor : (b - 1) * (b + 1) = 0 := by
      calc
        (b - 1) * (b + 1) = b * b - 1 := by ring
        _ = 0 := by rw [hb, sub_self]
    refine ⟨ha, ?_⟩
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp h)
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨1, isUnit_one, by simp, by simp⟩
    · let J : Matrix (Fin 2) (Fin 2) k := !![1, 0; 0, -1]
      have hJJ : J * J = 1 := by
        simp [J, Matrix.mul_fin_two, Matrix.one_fin_two, neg_mul, mul_neg]
      have hJ : IsUnit J := ⟨⟨J, J, hJJ, hJJ⟩, rfl⟩
      refine ⟨J, hJ, ?_, ?_⟩
      · simp [J, D, Matrix.mul_fin_two, neg_mul, mul_neg]
      · apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [J, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.smul_apply, smul_eq_mul, neg_mul, mul_neg]
