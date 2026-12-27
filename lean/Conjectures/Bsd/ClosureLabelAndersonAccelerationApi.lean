import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelAndersonAccelerationApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {x y b : ℝ}, 0 ≤ b → b ≤ 1 → x ≤ y → x ≤ (1 - b) * x + b * y ∧ (1 - b) * x + b * y ≤ y ∧ (1 - b) * x + b * y - x = b * (y - x) ∧ 0 ≤ b * (y - x)) ∧ ((92 : ℝ) * 4 = 368 ∧ (368 : ℝ) / 92 = 4 ∧ (368 : ℝ) - 4 = 364 ∧ (4 : ℝ) ≤ 368) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 86 * (a + b) = 86 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (439 * x) / w = 439 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y b hb hb1 hxy
    have hlow : 0 ≤ b * (y - x) := mul_nonneg hb (sub_nonneg.mpr hxy)
    have hhigh : 0 ≤ (1 - b) * (y - x) :=
      mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hxy)
    have hleft : (1 - b) * x + b * y - x = b * (y - x) := by ring
    have hright : y - ((1 - b) * x + b * y) = (1 - b) * (y - x) := by ring
    refine ⟨sub_nonneg.mp ?_, sub_nonneg.mp ?_, hleft, hlow⟩
    · rwa [hleft]
    · rwa [hright]
  · norm_num
  · intro a b n ha hb hsum
    exact ⟨by linarith, by linarith, by linarith, by rw [hsum]⟩
  · intro x w hw
    refine ⟨?_, ?_, sub_self _, div_one _⟩
    · field_simp [ne_of_gt hw]
    · simp only [div_eq_mul_inv, mul_assoc]
