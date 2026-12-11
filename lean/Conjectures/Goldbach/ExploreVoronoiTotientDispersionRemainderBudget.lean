import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreVoronoiTotientDispersionRemainderBudget : (letI := Classical.propDecidable;
∀ (X Q c_main C_V C_W R_main E_vor E_disp : ℝ), 4 ≤ X → 2 ≤ Q → 0 < c_main → 0 < C_V → 0 < C_W → c_main * X / (Real.log X) ^ 2 ≤ R_main → |E_vor| ≤ C_V * X ^ ((1 : ℝ) / 3) * Real.log X → |E_disp| ≤ C_W * X * (Real.log X) ^ 3 / Q → (4 * C_W / c_main) * (Real.log X) ^ 5 ≤ Q → (4 * C_V / c_main) * (Real.log X) ^ 3 ≤ X ^ ((2 : ℝ) / 3) → (1 / 2) * c_main * X / (Real.log X) ^ 2 ≤ R_main + E_vor + E_disp ∧ 0 < R_main + E_vor + E_disp) := by
  intro X Q c_main C_V C_W R_main E_vor E_disp hX hQ hc hCV hCW hmain hvor hdisp hQbd hXbd
  have hXpos : 0 < X := by linarith
  have hQpos : 0 < Q := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < (Real.log X) ^ 2 := by positivity
  have hX13 : 0 < X ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hXpos _
  have hXsplit : X ^ ((1 : ℝ) / 3) * X ^ ((2 : ℝ) / 3) = X := by
    rw [← Real.rpow_add hXpos]
    norm_num
  have hE_vor : |E_vor| ≤ (1 / 4) * c_main * X / (Real.log X) ^ 2 := by
    refine le_trans hvor ?_
    rw [le_div_iff₀ hlog2]
    have h1 : 4 * C_V * (Real.log X) ^ 3 ≤ c_main * X ^ ((2 : ℝ) / 3) := by
      have hmul := mul_le_mul_of_nonneg_left hXbd (le_of_lt hc)
      have hsimp : c_main * ((4 * C_V / c_main) * (Real.log X) ^ 3) = 4 * C_V * (Real.log X) ^ 3 := by
        field_simp
      linarith
    have h2 : (4 * C_V * (Real.log X) ^ 3) * X ^ ((1 : ℝ) / 3) ≤
        (c_main * X ^ ((2 : ℝ) / 3)) * X ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hX13)
    have h3 : (c_main * X ^ ((2 : ℝ) / 3)) * X ^ ((1 : ℝ) / 3) = c_main * X := by
      calc
        (c_main * X ^ ((2 : ℝ) / 3)) * X ^ ((1 : ℝ) / 3)
            = c_main * (X ^ ((1 : ℝ) / 3) * X ^ ((2 : ℝ) / 3)) := by ring
        _ = c_main * X := by rw [hXsplit]
    have h4 : C_V * X ^ ((1 : ℝ) / 3) * Real.log X * (Real.log X) ^ 2 =
        (1 / 4) * ((4 * C_V * (Real.log X) ^ 3) * X ^ ((1 : ℝ) / 3)) := by ring
    linarith
  have hE_disp : |E_disp| ≤ (1 / 4) * c_main * X / (Real.log X) ^ 2 := by
    refine le_trans hdisp ?_
    rw [div_le_div_iff₀ hQpos hlog2]
    have h1 : 4 * C_W * (Real.log X) ^ 5 ≤ c_main * Q := by
      have hmul := mul_le_mul_of_nonneg_left hQbd (le_of_lt hc)
      have hsimp : c_main * ((4 * C_W / c_main) * (Real.log X) ^ 5) = 4 * C_W * (Real.log X) ^ 5 := by
        field_simp
      linarith
    have h2 : C_W * X * (Real.log X) ^ 3 * (Real.log X) ^ 2 =
        (1 / 4) * X * (4 * C_W * (Real.log X) ^ 5) := by ring
    have h3 : (1 / 4) * c_main * X * Q = (1 / 4) * X * (c_main * Q) := by ring
    nlinarith
  have hv_lo : -((1 / 4) * c_main * X / (Real.log X) ^ 2) ≤ E_vor := (abs_le.1 hE_vor).1
  have hd_lo : -((1 / 4) * c_main * X / (Real.log X) ^ 2) ≤ E_disp := (abs_le.1 hE_disp).1
  have hsurv : (1 / 2) * c_main * X / (Real.log X) ^ 2 ≤ R_main + E_vor + E_disp := by
    have hlin : (1 / 2) * c_main * X / (Real.log X) ^ 2 =
        c_main * X / (Real.log X) ^ 2 - (1 / 4) * c_main * X / (Real.log X) ^ 2 -
          (1 / 4) * c_main * X / (Real.log X) ^ 2 := by ring
    linarith
  have hpos : 0 < (1 / 2) * c_main * X / (Real.log X) ^ 2 := by positivity
  exact ⟨hsurv, lt_of_lt_of_le hpos hsurv⟩
