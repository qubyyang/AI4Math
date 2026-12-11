import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExplorePageSiegelZeroRepulsionExclusionInterval : (letI := Classical.propDecidable;
∀ (x Q c A β : ℝ), Real.exp 1 < x → 1 < Q → 0 < c → 0 < A → β ≤ 1 - c / Real.log Q → x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) ∧ ((A / c) * Real.log Q * Real.log (Real.log x) ≤ Real.log x → x ^ β ≤ x / (Real.log x) ^ A)) := by
  intro x Q c A β hx hQ hc _ hβ
  have hxpos : 0 < x := (Real.exp_pos 1).trans hx
  have hlogx1 : 1 < Real.log x := by
    have h := Real.log_lt_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at h
  have hlogx : 0 < Real.log x := zero_lt_one.trans hlogx1
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  have hpart1 : x ^ β ≤ x * Real.exp (-c * Real.log x / Real.log Q) := by
    rw [Real.rpow_def_of_pos hxpos]
    conv_rhs => rw [← Real.exp_log hxpos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul : Real.log x * β ≤ Real.log x * (1 - c / Real.log Q) :=
      mul_le_mul_of_nonneg_left hβ hlogx.le
    refine hmul.trans_eq ?_
    rw [Real.log_exp]
    ring
  refine ⟨hpart1, fun hcond => ?_⟩
  refine hpart1.trans ?_
  have h2 : A * Real.log (Real.log x) ≤ c * Real.log x / Real.log Q := by
    have h1 : A * Real.log Q * Real.log (Real.log x) ≤ c * Real.log x := by
      have hmul := mul_le_mul_of_nonneg_left hcond hc.le
      have hc0 : c ≠ 0 := hc.ne'
      have heq : c * ((A / c) * Real.log Q * Real.log (Real.log x)) =
          A * Real.log Q * Real.log (Real.log x) := by field_simp [hc0]
      linarith
    exact (le_div_iff₀ hlogQ).mpr (by linarith)
  have hexp_le : Real.exp (-c * Real.log x / Real.log Q) ≤ ((Real.log x) ^ A)⁻¹ := by
    rw [Real.rpow_def_of_pos hlogx, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : -c * Real.log x / Real.log Q = -(c * Real.log x / Real.log Q) := by ring
    linarith
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hexp_le hxpos.le
