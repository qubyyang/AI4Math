import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthTuranHlExplicitFormulaDominanceThreshold : (letI := Classical.propDecidable;
∀ (γ C_HL T₀ : ℝ), 0 < γ → γ < 1 → 0 < C_HL → 2 ≤ T₀ → let δ := (1 - γ) / 2; 4 * (4 * C_HL / δ) ^ (1 / δ) < T₀ → 4 * C_HL * Real.log (4 * T₀) / T₀ < T₀ ^ (-γ)) := by
  intro γ C_HL T₀ _hγ0 hγ1 hCHL hT₀ δ hthresh
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  have hTpos : 0 < T₀ := by linarith
  have h4Tpos : 0 < 4 * T₀ := by linarith
  have hlog_le : Real.log (4 * T₀) ≤ (4 * T₀) ^ δ / δ := by
    have h1 : Real.log ((4 * T₀) ^ δ) ≤ (4 * T₀) ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h4Tpos δ)
    rw [Real.log_rpow h4Tpos] at h1
    have h2 : δ * Real.log (4 * T₀) ≤ (4 * T₀) ^ δ := by linarith
    exact (le_div_iff₀ hδpos).mpr (by linarith)
  have hpow_lt : 4 * C_HL / δ * (4 : ℝ) ^ δ < T₀ ^ δ := by
    have hdiv : (4 * C_HL / δ) ^ (1 / δ) < T₀ / 4 := by linarith
    have hr := Real.rpow_lt_rpow (by positivity) hdiv hδpos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδpos.ne', Real.rpow_one] at hr
    rw [Real.div_rpow hTpos.le (by norm_num : (0 : ℝ) ≤ 4) δ] at hr
    have h4δ : (0 : ℝ) < (4 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
    exact (lt_div_iff₀ h4δ).mp hr
  have hstep1 : 4 * C_HL * Real.log (4 * T₀) / T₀ ≤
      (4 * C_HL / δ * (4 : ℝ) ^ δ) * (T₀ ^ δ / T₀) := by
    have hle : 4 * C_HL * Real.log (4 * T₀) / T₀ ≤ 4 * C_HL * ((4 * T₀) ^ δ / δ) / T₀ := by
      refine div_le_div_of_nonneg_right ?_ hTpos.le
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have heq : 4 * C_HL * ((4 * T₀) ^ δ / δ) / T₀ =
        (4 * C_HL / δ * (4 : ℝ) ^ δ) * (T₀ ^ δ / T₀) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hTpos.le]
      ring
    exact hle.trans_eq heq
  have hTδ_div_pos : 0 < T₀ ^ δ / T₀ := div_pos (Real.rpow_pos_of_pos hTpos δ) hTpos
  have hstep2 : (4 * C_HL / δ * (4 : ℝ) ^ δ) * (T₀ ^ δ / T₀) < T₀ ^ δ * (T₀ ^ δ / T₀) :=
    mul_lt_mul_of_pos_right hpow_lt hTδ_div_pos
  have hstep3 : T₀ ^ δ * (T₀ ^ δ / T₀) = T₀ ^ (-γ) := by
    rw [← mul_div_assoc, ← Real.rpow_add hTpos]
    have h1 : T₀ = T₀ ^ (1 : ℝ) := (Real.rpow_one T₀).symm
    conv_lhs => arg 2; rw [h1]
    rw [← Real.rpow_sub hTpos]
    congr 1
    dsimp only [δ]
    ring
  exact lt_of_le_of_lt hstep1 (hstep2.trans_eq hstep3)
