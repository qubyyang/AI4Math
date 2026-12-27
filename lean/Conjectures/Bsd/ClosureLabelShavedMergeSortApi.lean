import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelShavedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 49 ≤ b / 49 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 49 * a ≤ a + 48 * b) ∧ ((440 : ℝ) * 3 = 1320 ∧ (1320 : ℝ) / 440 = 3 ∧ (1320 : ℝ) - 3 = 1317 ∧ (3 : ℝ) ≤ 1320) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 434 * (a + b) = 434 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (3011 * x) / w = 3011 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · norm_num
  · intro a b n ha hb hab
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    have hw0 : w ≠ 0 := ne_of_gt hw
    exact ⟨by field_simp [hw0], by ring, by ring, by ring⟩
