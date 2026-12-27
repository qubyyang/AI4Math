import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelPaddedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 57 → d / 58 ≤ 1 ∧ 0 ≤ d / 58 ∧ d ≤ 58 ∧ 0 ≤ 57 - d) ∧ ((312 : ℝ) * 4 = 1248 ∧ (1248 : ℝ) / 312 = 4 ∧ (1248 : ℝ) - 4 = 1244 ∧ (4 : ℝ) ≤ 1248) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 306 * (a + b) = 306 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2011 * x) / w = 2011 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd57
    refine ⟨?_, div_nonneg hd (by norm_num), ?_, sub_nonneg.mpr hd57⟩
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 58)).2
      linarith
    · linarith
  · norm_num
  · intro a b n ha hb hsum
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · rw [hsum]
  · intro x w hw
    refine ⟨?_, ?_, sub_self _, div_one _⟩
    · field_simp [ne_of_gt hw]
    · simp only [div_eq_mul_inv, mul_assoc]
