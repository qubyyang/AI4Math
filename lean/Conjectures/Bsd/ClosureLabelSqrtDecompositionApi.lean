import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelSqrtDecompositionApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {b n : ℝ}, 0 < b → b ≤ n → b ≤ n ∧ 0 ≤ n - b ∧ b + (n - b) = n ∧ 0 < b) ∧ ((9 : ℝ) / 3 = 3 ∧ (3 : ℝ) * 3 = 9 ∧ (9 : ℝ) - 3 = 6 ∧ (6 : ℝ) > 3) ∧ (∀ {a t : ℝ}, 0 ≤ t → a ≤ a + t ∧ (a + t) - t = a ∧ a + t - a = t ∧ 0 ≤ t) ∧ (∀ {l r n : ℝ}, 0 ≤ l → l ≤ r → r ≤ n → l ≤ n ∧ 0 ≤ r - l ∧ l + (r - l) = r ∧ r - l ≤ n))) := by
  intro R instRing instMetric α β instα instβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b n hb hbn
    exact ⟨hbn, sub_nonneg.mpr hbn, by ring, hb⟩
  · norm_num
  · intro a t ht
    exact ⟨by linarith, by ring, by ring, ht⟩
  · intro l r n hl hlr hrn
    exact ⟨hlr.trans hrn, sub_nonneg.mpr hlr, by ring, by linarith⟩
