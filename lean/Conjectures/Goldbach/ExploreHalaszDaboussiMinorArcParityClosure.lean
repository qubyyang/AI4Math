import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreHalaszDaboussiMinorArcParityClosure : (letI := Classical.propDecidable;
∀ (Y c_maj C₁ C₂ M δ R_maj E_pret E_minor : ℝ), 0 < Y → 0 < c_maj → 0 < C₁ → 0 < C₂ → 0 ≤ M → 0 < δ → c_maj * Y ≤ R_maj → |E_pret| ≤ C₁ * (1 + M) * Real.exp (-M) * Y → |E_minor| ≤ C₂ * Real.sqrt (2 * δ) * Y → 2 * Real.log (8 * C₁ / c_maj) ≤ M → δ ≤ c_maj ^ 2 / (32 * C₂ ^ 2) → (1 / 2) * c_maj * Y ≤ R_maj + E_pret + E_minor ∧ 0 < R_maj + E_pret + E_minor) := by
  intro Y c_maj C₁ C₂ M δ R_maj E_pret E_minor hY hcmaj hC1 hC2 _hM _hδ hRmaj hEpret hEminor hMlog hδle
  have hpret_env : (1 + M) * Real.exp (-M) ≤ c_maj / (4 * C₁) := by
    have h1 : 1 + M ≤ 2 * Real.exp (M / 2) := by
      have hexp := Real.add_one_le_exp (M / 2)
      linarith
    have h2 : (1 + M) * Real.exp (-M) ≤ 2 * Real.exp (-(M / 2)) := by
      calc (1 + M) * Real.exp (-M)
          ≤ (2 * Real.exp (M / 2)) * Real.exp (-M) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 * (Real.exp (M / 2) * Real.exp (-M)) := by ring
        _ = 2 * Real.exp (M / 2 + -M) := by rw [← Real.exp_add]
        _ = 2 * Real.exp (-(M / 2)) := by congr 2; ring
    have h3 : Real.exp (-(M / 2)) ≤ c_maj / (8 * C₁) := by
      have harg : -(M / 2) ≤ -Real.log (8 * C₁ / c_maj) := by linarith
      calc Real.exp (-(M / 2))
          ≤ Real.exp (-Real.log (8 * C₁ / c_maj)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (8 * C₁ / c_maj)))⁻¹ := Real.exp_neg _
        _ = (8 * C₁ / c_maj)⁻¹ := by rw [Real.exp_log (by positivity)]
        _ = c_maj / (8 * C₁) := by field_simp
    calc (1 + M) * Real.exp (-M)
        ≤ 2 * Real.exp (-(M / 2)) := h2
      _ ≤ 2 * (c_maj / (8 * C₁)) := by linarith
      _ = c_maj / (4 * C₁) := by field_simp; ring
  have hEpret_bd : |E_pret| ≤ (1 / 4) * c_maj * Y := by
    calc |E_pret|
        ≤ C₁ * (1 + M) * Real.exp (-M) * Y := hEpret
      _ = C₁ * Y * ((1 + M) * Real.exp (-M)) := by ring
      _ ≤ C₁ * Y * (c_maj / (4 * C₁)) :=
          mul_le_mul_of_nonneg_left hpret_env (by positivity)
      _ = (1 / 4) * c_maj * Y := by field_simp
  have hsqrt_bd : Real.sqrt (2 * δ) ≤ c_maj / (4 * C₂) := by
    have hsq : 2 * δ ≤ (c_maj / (4 * C₂)) ^ 2 := by
      have hcalc : (c_maj / (4 * C₂)) ^ 2 = 2 * (c_maj ^ 2 / (32 * C₂ ^ 2)) := by
        field_simp; ring
      rw [hcalc]
      linarith
    calc Real.sqrt (2 * δ)
        ≤ Real.sqrt ((c_maj / (4 * C₂)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = c_maj / (4 * C₂) := Real.sqrt_sq (by positivity)
  have hEminor_bd : |E_minor| ≤ (1 / 4) * c_maj * Y := by
    calc |E_minor|
        ≤ C₂ * Real.sqrt (2 * δ) * Y := hEminor
      _ = C₂ * Y * Real.sqrt (2 * δ) := by ring
      _ ≤ C₂ * Y * (c_maj / (4 * C₂)) :=
          mul_le_mul_of_nonneg_left hsqrt_bd (by positivity)
      _ = (1 / 4) * c_maj * Y := by field_simp
  have hp1 := (abs_le.mp hEpret_bd).1
  have hm1 := (abs_le.mp hEminor_bd).1
  have hlow : (1 / 2) * c_maj * Y ≤ R_maj + E_pret + E_minor := by linarith
  have hpos : (0 : ℝ) < (1 / 2) * c_maj * Y := by positivity
  exact ⟨hlow, lt_of_lt_of_le hpos hlow⟩
