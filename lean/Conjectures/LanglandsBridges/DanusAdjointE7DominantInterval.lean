import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Order

theorem Conjectures.LanglandsBridges.DanusAdjointE7DominantInterval : (by
  classical
  exact
    let A : Matrix (Fin 7) (Fin 7) ℤ :=
      !![2,-1,-1,0,-1,0,0; -1,2,0,0,0,0,0; -1,0,2,-1,0,0,0;
        0,0,-1,2,0,0,0; -1,0,0,0,2,-1,0; 0,0,0,0,-1,2,-1; 0,0,0,0,0,-1,2]
    let θ : Fin 7 → ℤ := ![4,2,3,2,3,2,1]
    ∀ x : Fin 7 → ℤ, ((x ≤ θ ∧ 0 ≤ A.mulVec x) ↔ (x = 0 ∨ x = θ))) := by
  classical
  intro A θ x
  have rows (v : Fin 7 → ℤ) : A.mulVec v =
      ![2 * v 0 - v 1 - v 2 - v 4, 2 * v 1 - v 0, 2 * v 2 - v 0 - v 3,
        2 * v 3 - v 2, 2 * v 4 - v 0 - v 5, 2 * v 5 - v 4 - v 6, 2 * v 6 - v 5] := by
    funext i
    fin_cases i <;>
      simp [A, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_ofNat, sub_eq_add_neg,
        neg_mul, add_assoc, add_comm, add_left_comm]
  constructor
  · intro ⟨upper, dominant⟩
    change ∀ i : Fin 7, x i ≤ θ i at upper
    change ∀ i : Fin 7, 0 ≤ (A.mulVec x) i at dominant
    rw [rows x] at dominant
    have u0 : x 0 ≤ 4 := upper 0
    have u1 : x 1 ≤ 2 := upper 1
    have u2 : x 2 ≤ 3 := upper 2
    have u3 : x 3 ≤ 2 := upper 3
    have u4 : x 4 ≤ 3 := upper 4
    have u5 : x 5 ≤ 2 := upper 5
    have u6 : x 6 ≤ 1 := upper 6
    have p0 : 0 ≤ 2 * x 0 - x 1 - x 2 - x 4 := dominant 0
    have p1 : 0 ≤ 2 * x 1 - x 0 := dominant 1
    have p2 : 0 ≤ 2 * x 2 - x 0 - x 3 := dominant 2
    have p3 : 0 ≤ 2 * x 3 - x 2 := dominant 3
    have p4 : 0 ≤ 2 * x 4 - x 0 - x 5 := dominant 4
    have p5 : 0 ≤ 2 * x 5 - x 4 - x 6 := dominant 5
    have p6 : 0 ≤ 2 * x 6 - x 5 := dominant 6
    have center_nonneg : 0 ≤ x 0 := by linarith only [p0, p1, p2, p3, p4, p5, p6]
    have middle_bound : 2 * x 0 ≤ 3 * x 2 := by linarith only [p2, p3]
    have long_bound : 3 * x 0 ≤ 4 * x 4 := by linarith only [p4, p5, p6]
    have tail_bound : 2 * x 4 ≤ 3 * x 5 := by linarith only [p5, p6]
    have center_cases : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 ∨ x 0 = 3 ∨ x 0 = 4 := by omega
    rcases center_cases with h | h | h | h | h
    · have z1 : x 1 = 0 := by omega
      have z2 : x 2 = 0 := by omega
      have z4 : x 4 = 0 := by omega
      have z3 : x 3 = 0 := by omega
      have z5 : x 5 = 0 := by omega
      have z6 : x 6 = 0 := by omega
      left
      funext i
      fin_cases i <;> first
        | exact h
        | exact z1
        | exact z2
        | exact z3
        | exact z4
        | exact z5
        | exact z6
    · omega
    · omega
    · omega
    · have t1 : x 1 = 2 := by omega
      have t2 : x 2 = 3 := by omega
      have t4 : x 4 = 3 := by omega
      have t3 : x 3 = 2 := by omega
      have t5 : x 5 = 2 := by omega
      have t6 : x 6 = 1 := by omega
      right
      funext i
      fin_cases i <;> first
        | exact h
        | exact t1
        | exact t2
        | exact t3
        | exact t4
        | exact t5
        | exact t6
  · rintro (rfl | rfl)
    · constructor
      · change ∀ i : Fin 7, (0 : ℤ) ≤ θ i
        intro i
        fin_cases i <;> norm_num [θ]
      · simp only [Matrix.mulVec_zero, le_refl]
    · refine ⟨le_rfl, ?_⟩
      rw [rows θ]
      intro i
      fin_cases i <;> norm_num [θ]
