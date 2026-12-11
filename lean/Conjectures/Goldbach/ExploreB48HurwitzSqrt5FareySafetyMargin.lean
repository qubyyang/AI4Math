import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreB48HurwitzSqrt5FareySafetyMargin : (letI := Classical.propDecidable;
let phi : ℝ := (1 + Real.sqrt 5) / 2;
(phi ^ 2 = phi + 1 ∧ phi - phi⁻¹ = 1) ∧
((1 : ℝ) / 20 < (1 : ℝ) / 2 - 1 / Real.sqrt 5) ∧
(∀ (alpha : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q →
  |alpha - (p : ℝ) / (q : ℝ)| ≤ 1 / (Real.sqrt 5 * (q : ℝ) ^ 2) →
  (1 : ℝ) / (20 * (q : ℝ) ^ 2) < (1 : ℝ) / (2 * (q : ℝ) ^ 2) - |alpha - (p : ℝ) / (q : ℝ)|)) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by positivity
  have hmargin : (1 : ℝ) / 20 < (1 : ℝ) / 2 - 1 / Real.sqrt 5 := by
    have hlt : 20 < 9 * Real.sqrt 5 := by nlinarith [hsq5, hpos5]
    have hdiv : 1 / Real.sqrt 5 < 9 / 20 := by
      rw [div_lt_div_iff₀ hpos5 (by norm_num)]
      linarith
    linarith
  refine ⟨⟨?_, ?_⟩, hmargin, ?_⟩
  · nlinarith [hsq5]
  · have hphi_ne : (1 + Real.sqrt 5) / 2 ≠ 0 := hphi_pos.ne'
    field_simp
    nlinarith [hsq5]
  · intro alpha p q hq hbound
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have hdiv_lt :
        ((1 : ℝ) / 20) / (q : ℝ) ^ 2 < ((1 : ℝ) / 2 - 1 / Real.sqrt 5) / (q : ℝ) ^ 2 :=
      div_lt_div_of_pos_right hmargin hq2_pos
    have hL : ((1 : ℝ) / 20) / (q : ℝ) ^ 2 = (1 : ℝ) / (20 * (q : ℝ) ^ 2) := by
      field_simp
    have hR : ((1 : ℝ) / 2 - 1 / Real.sqrt 5) / (q : ℝ) ^ 2 =
        (1 : ℝ) / (2 * (q : ℝ) ^ 2) - 1 / (Real.sqrt 5 * (q : ℝ) ^ 2) := by
      field_simp
    rw [hL, hR] at hdiv_lt
    linarith
