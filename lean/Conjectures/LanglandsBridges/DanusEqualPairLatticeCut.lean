import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order

theorem Conjectures.LanglandsBridges.DanusEqualPairLatticeCut : (by
  classical
  exact
    ∀ (c : Fin 6 → ℕ),
      let C : Matrix (Fin 6) (Fin 6) ℤ :=
        !![2,-1,-1,0,-1,0; -1,2,0,0,0,0; -1,0,2,-1,0,0;
           0,0,-1,2,0,0; -1,0,0,0,2,-1; 0,0,0,0,-1,2]
      ((6*c 0+3*c 1+5*c 2+c 3+4*c 4+2*c 5 ≤ 2 ∧
        ∃ z : Fin 6 → ℤ, C.mulVec z = ![0,0,0,2,0,0] - fun i => (c i : ℤ)) ↔
       (c = ![0,0,0,2,0,0] ∨ c = ![0,0,0,0,0,1]))) := by
  intro c C
  have mulRow (v : Fin 6 → ℤ) (i : Fin 6) :
      C.mulVec v i = C i 0 * v 0 + (C i 1 * v 1 +
        (C i 2 * v 2 + (C i 3 * v 3 + (C i 4 * v 4 + C i 5 * v 5)))) := by
    simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] <;> rfl
  constructor
  · rintro ⟨hbound, z, hz⟩
    have hc0 : c 0 = 0 := by omega
    have hc1 : c 1 = 0 := by omega
    have hc2 : c 2 = 0 := by omega
    have hc4 : c 4 = 0 := by omega
    have hsmall : c 3 + 2 * c 5 ≤ 2 := by omega
    let k : ℤ := -z 2 + z 3 + z 4 - z 5
    have hmultiple : (2 : ℤ) - (c 3 : ℤ) + (c 5 : ℤ) = 3 * k := by
      have hr2 := congrFun hz (2 : Fin 6)
      have hr3 := congrFun hz (3 : Fin 6)
      have hr4 := congrFun hz (4 : Fin 6)
      have hr5 := congrFun hz (5 : Fin 6)
      simp only [mulRow, Pi.sub_apply] at hr2 hr3 hr4 hr5
      norm_num [C, hc2, hc4] at hr2 hr3 hr4 hr5
      dsimp only [k]
      omega
    have hk : k = 0 ∨ k = 1 := by
      have hlo : 0 ≤ k := by omega
      have hhi : k ≤ 1 := by omega
      omega
    have vector_eq (a b : ℕ) (ha : c 3 = a) (hb : c 5 = b) :
        c = ![0,0,0,a,0,b] := by
      funext i
      fin_cases i <;> assumption
    rcases hk with hk | hk
    · exact Or.inl (vector_eq 2 0 (by omega) (by omega))
    · exact Or.inr (vector_eq 0 1 (by omega) (by omega))
  · rintro (rfl | rfl)
    · refine ⟨by decide, ⟨0, ?_⟩⟩
      funext i
      fin_cases i <;> rw [mulRow] <;> norm_num [C, Pi.sub_apply]
    · refine ⟨by decide, ⟨![2,1,2,2,1,0], ?_⟩⟩
      funext i
      fin_cases i <;> rw [mulRow] <;> norm_num [C, Pi.sub_apply]
