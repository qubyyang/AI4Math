import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelOscillatingMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 11 * c) / 12 ∧ (a + 11 * c) / 12 ≤ c ∧ 0 ≤ c - a) ∧ ((221 : ℝ) * 4 = 884 ∧ (884 : ℝ) / 221 = 4 ∧ (884 : ℝ) - 4 = 880 ∧ (4 : ℝ) ≤ 884) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 215 * (a + b) = 215 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1307 * x) / w = 1307 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c h
    exact ⟨h, by linarith, by linarith, sub_nonneg.mpr h⟩
  · norm_num
  · intro a b n ha hb h
    exact ⟨by linarith, by linarith, by linarith, by rw [h]⟩
  · intro x w hw
    exact ⟨div_mul_cancel₀ x (ne_of_gt hw), mul_div_assoc _ _ _, sub_self _, div_one _⟩
