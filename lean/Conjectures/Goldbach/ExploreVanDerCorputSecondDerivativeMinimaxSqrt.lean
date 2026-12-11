import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.ExploreVanDerCorputSecondDerivativeMinimaxSqrt : (letI := Classical.propDecidable;
∀ (N lam : ℝ), 1 ≤ N → 0 < lam →
  (2 * Real.sqrt N ≤ N * Real.sqrt lam + 1 / Real.sqrt lam) ∧
  (N * Real.sqrt lam + 1 / Real.sqrt lam = 2 * Real.sqrt N ↔ lam = 1 / N)) := by
  intro N lam hN hlam
  have hNpos : 0 < N := by linarith
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have ht : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have ht2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hdiff :
      N * Real.sqrt lam + 1 / Real.sqrt lam - 2 * Real.sqrt N =
        (Real.sqrt N * Real.sqrt lam - 1) ^ 2 / Real.sqrt lam := by
    have ht0 : Real.sqrt lam ≠ 0 := ht.ne'
    field_simp [ht0]
    nlinarith [hs2]
  constructor
  · have hnn : 0 ≤ (Real.sqrt N * Real.sqrt lam - 1) ^ 2 / Real.sqrt lam :=
      div_nonneg (sq_nonneg _) ht.le
    linarith
  · constructor
    · intro heq
      have h0 : (Real.sqrt N * Real.sqrt lam - 1) ^ 2 / Real.sqrt lam = 0 := by linarith
      have hsq : (Real.sqrt N * Real.sqrt lam - 1) ^ 2 = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right ht.ne'
      have hprod : Real.sqrt N * Real.sqrt lam = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hNlam : N * lam = 1 := by
        calc
          N * lam = Real.sqrt N ^ 2 * Real.sqrt lam ^ 2 := by rw [hs2, ht2]
          _ = (Real.sqrt N * Real.sqrt lam) ^ 2 := by ring
          _ = 1 := by rw [hprod]; norm_num
      have hN0 : N ≠ 0 := hNpos.ne'
      field_simp [hN0]
      linarith
    · intro hlam_eq
      have hprod : Real.sqrt N * Real.sqrt lam = 1 := by
        rw [hlam_eq, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div_cancel hs.ne']
      have h0 : (Real.sqrt N * Real.sqrt lam - 1) ^ 2 / Real.sqrt lam = 0 := by
        rw [hprod]; norm_num
      linarith
