import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelSimpsonRuleApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, ((b - a) / 6) * (1 + 4 + 1) = b - a ∧ ((1 : ℝ) + 4 + 1) / 6 = 1 ∧ (4 : ℝ) / 6 = 2 / 3) ∧ ((1 : ℝ) / 6 * (0 + 4 * (1 / 2) ^ 2 + 1) = 1 / 3 ∧ (1 : ℝ) / 6 * (0 + 4 * (1 / 2) ^ 3 + 1) = 1 / 4 ∧ ((0 : ℝ) + 1) / 2 = 1 / 2 ∧ (1 : ℝ) / 3 < 1 / 2) ∧ (∀ {h : ℝ}, 0 ≤ h → h ≤ 1 → h ^ 5 ≤ h ^ 4 ∧ (h / 2) ^ 4 = h ^ 4 / 16 ∧ h ^ 4 / 16 ≤ h ^ 4) ∧ (∀ {h f0 f1 f2 : ℝ}, h / 3 * (f0 + 4 * f1 + f2) = h / 3 * f0 + 4 * h / 3 * f1 + h / 3 * f2 ∧ h / 3 * (f0 + 4 * f1 + f2) - h / 3 * (f0 + 2 * f1 + f2) = 2 * h / 3 * f1))) := by
  intro R instRing instMetric α β instα instβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨by ring, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro h h_nonneg h_le_one
    have h_pow_nonneg : 0 ≤ h ^ 4 := by positivity
    refine ⟨?_, by ring, by linarith only [h_pow_nonneg]⟩
    calc
      h ^ 5 = h ^ 4 * h := by ring
      _ ≤ h ^ 4 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h_le_one h_pow_nonneg
  · intro h f0 f1 f2
    exact ⟨by ring, by ring⟩
