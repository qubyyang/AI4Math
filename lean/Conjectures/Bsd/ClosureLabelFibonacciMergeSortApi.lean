import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelFibonacciMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a c : ℝ}, a ≤ c → a ≤ c ∧ a ≤ (a + 10 * c) / 11 ∧ (a + 10 * c) / 11 ≤ c ∧ 0 ≤ c - a) ∧ ((215 : ℝ) * 4 = 860 ∧ (860 : ℝ) / 215 = 4 ∧ (860 : ℝ) - 4 = 856 ∧ (4 : ℝ) ≤ 860) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 209 * (a + b) = 209 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1283 * x) / w = 1283 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c hac
    exact ⟨hac, by linarith, by linarith, by linarith⟩
  · norm_num
  · intro a b n ha hb h
    exact ⟨by linarith, by linarith, by linarith, by rw [h]⟩
  · intro x w hw
    refine ⟨?_, ?_, sub_self _, div_one _⟩
    · field_simp [ne_of_gt hw]
    · rw [mul_div_assoc]
