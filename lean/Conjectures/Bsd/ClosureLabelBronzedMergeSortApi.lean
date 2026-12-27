import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelBronzedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a g : ℝ}, 0 < g → a ≤ a + g ∧ g / 44 ≤ g ∧ 0 ≤ g * g ∧ (a + g) - g = a) ∧ ((409 : ℝ) * 4 = 1636 ∧ (1636 : ℝ) / 409 = 4 ∧ (1636 : ℝ) - 4 = 1632 ∧ (4 : ℝ) ≤ 1636) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 403 * (a + b) = 403 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2749 * x) / w = 2749 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a g hg
    refine ⟨by linarith, by linarith, by nlinarith, by ring⟩
  · norm_num
  · intro a b n ha hb h
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro x w hw
    have hw' : w ≠ 0 := ne_of_gt hw
    refine ⟨by field_simp [hw'], by ring, by ring, by ring⟩
