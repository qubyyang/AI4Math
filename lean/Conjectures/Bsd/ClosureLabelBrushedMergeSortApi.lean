import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBrushedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 38 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((373 : ℝ) * 4 = 1492 ∧ (1492 : ℝ) / 373 = 4 ∧ (1492 : ℝ) - 4 = 1488 ∧ (4 : ℝ) ≤ 1492) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 367 * (a + b) = 367 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2459 * x) / w = 2459 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨fun hg => ⟨by linarith, by linarith, mul_nonneg hg.le hg.le, by ring⟩, ?_, ?_, ?_⟩
  · norm_num
  · intro a b n ha hb hab
    exact ⟨by linarith, by linarith, by linarith, by rw [hab]⟩
  · intro x w hw
    have hw' : w ≠ 0 := ne_of_gt hw
    exact ⟨by field_simp [hw'], by ring, by ring, by ring⟩
