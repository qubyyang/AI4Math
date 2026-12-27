import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelCouponCrpApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (3 * (1 + 1 / 2 + 1 / 3 : ℝ) = 11 / 2 ∧ 9 * (1 + 1 / 4 + 1 / 9 : ℝ) - 11 / 2 = 27 / 4) ∧ (∀ {theta : ℝ}, 0 < theta → 2 / (theta + 3) + 1 / (theta + 3) + theta / (theta + 3) = 1 ∧ (theta / (theta + 3)) / (2 / (theta + 3)) = theta / 2) ∧ (∀ {theta : ℝ}, 0 < theta → theta ^ 2 / (theta * (theta + 1) * (theta + 2)) = theta / ((theta + 1) * (theta + 2)) ∧ 0 < theta / ((theta + 1) * (theta + 2))) ∧ ((1 - 1 / 2 : ℝ) ^ 3 = 1 / 8 ∧ 2 * (1 - (1 - 1 / 2 : ℝ) ^ 3) = 7 / 4 ∧ (1 - 1 / 3 : ℝ) ^ 2 = 4 / 9))) := by
  intro R ringR metricR α β measurableα measurableβ
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · intro theta htheta
    have h₃ : theta + 3 ≠ 0 := ne_of_gt (by positivity)
    constructor
    · field_simp [h₃] <;> ring
    · field_simp [h₃] <;> ring
  · intro theta htheta
    have h₁ : theta + 1 ≠ 0 := ne_of_gt (by positivity)
    have h₂ : theta + 2 ≠ 0 := ne_of_gt (by positivity)
    constructor
    · field_simp [ne_of_gt htheta, h₁, h₂] <;> ring
    · positivity
