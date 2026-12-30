import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusE6IntermediateCoroots : (by
  classical
  exact
    let q := fun x : Fin 6 → ℤ =>
      (∑ i, x i ^ 2) - x 0*x 1 - x 0*x 2 - x 2*x 3 - x 0*x 4 - x 4*x 5
    let μ : Fin 6 → ℤ := ![6,3,4,2,4,2]
    let θ : Fin 6 → ℤ := ![3,2,2,1,2,1]
    ∀ x : Fin 6 → ℤ,
      ((q x = 1 ∧ q (μ-x) = 1) ↔ (x = θ ∨ x = μ-θ))) := by
  intro q μ θ x
  have expand (y : Fin 6 → ℤ) :
      q y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2
        - y 0 * y 1 - y 0 * y 2 - y 2 * y 3 - y 0 * y 4 - y 4 * y 5 := by
    simp only [q, Fin.sum_univ_six]
  have complement (y : Fin 6 → ℤ) : q (μ - y) = q y + 3 - y 0 := by
    rw [expand (μ - y), expand y]
    simp only [Pi.sub_apply, μ, Matrix.cons_val]
    ring
  constructor
  · rintro ⟨hx, hy⟩
    have h0 : x 0 = 3 := by
      have h := complement x
      rw [hy, hx] at h
      omega
    let p : ℤ := (x 1 - 1) * (x 1 - 2)
    let a : ℤ := x 2 - 2
    let b : ℤ := x 3 - 1
    let c : ℤ := x 4 - 2
    let d : ℤ := x 5 - 1
    have hp : 0 ≤ p := by
      dsimp only [p]
      by_cases h : x 1 ≤ 1
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hs : 2 * p + a ^ 2 + b ^ 2 + (a - b) ^ 2 +
        c ^ 2 + d ^ 2 + (c - d) ^ 2 = 0 := by
      calc
        _ = 2 * (q x - 1) := by
          rw [expand x, h0]
          dsimp only [p, a, b, c, d]
          ring
        _ = 0 := by rw [hx] <;> norm_num
    have hparts : p = 0 ∧ a ^ 2 ≤ 0 ∧ b ^ 2 ≤ 0 ∧ c ^ 2 ≤ 0 ∧ d ^ 2 ≤ 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith only [hs, hp, sq_nonneg a, sq_nonneg b, sq_nonneg (a - b),
          sq_nonneg c, sq_nonneg d, sq_nonneg (c - d)]
    obtain ⟨hp0, ha, hb, hc, hd⟩ := hparts
    have h2 : x 2 = 2 := sub_eq_zero.mp ((sq_nonpos_iff a).mp ha)
    have h3 : x 3 = 1 := sub_eq_zero.mp ((sq_nonpos_iff b).mp hb)
    have h4 : x 4 = 2 := sub_eq_zero.mp ((sq_nonpos_iff c).mp hc)
    have h5 : x 5 = 1 := sub_eq_zero.mp ((sq_nonpos_iff d).mp hd)
    have eq_of_coords (y : Fin 6 → ℤ)
        (e0 : x 0 = y 0) (e1 : x 1 = y 1) (e2 : x 2 = y 2)
        (e3 : x 3 = y 3) (e4 : x 4 = y 4) (e5 : x 5 = y 5) : x = y := by
      funext i
      fin_cases i <;> first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5
    have hfactor : (x 1 - 1) * (x 1 - 2) = 0 := hp0
    rcases mul_eq_zero.mp hfactor with h | h
    · have h1 : x 1 = 1 := sub_eq_zero.mp h
      right
      apply eq_of_coords
      all_goals norm_num [Pi.sub_apply, μ, θ, Matrix.cons_val] <;> assumption
    · have h1 : x 1 = 2 := sub_eq_zero.mp h
      left
      apply eq_of_coords
      all_goals norm_num [θ, Matrix.cons_val] <;> assumption
  · have ht : q θ = 1 := by
      rw [expand θ]
      norm_num [θ, Matrix.cons_val]
    have hm : q (μ - θ) = 1 := by
      rw [complement θ, ht]
      norm_num [θ, Matrix.cons_val]
    rintro (h | h)
    · rw [h]
      exact ⟨ht, hm⟩
    · rw [h, sub_sub_cancel]
      exact ⟨hm, ht⟩
