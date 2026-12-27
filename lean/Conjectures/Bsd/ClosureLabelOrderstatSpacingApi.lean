import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelOrderstatSpacingApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {k : ℕ} {n : ℕ}, ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 ∧ (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1)) ∧ (∀ {a b : ℝ}, 0 < a → 0 < b → a * b / ((a + b) ^ 2 * (a + b + 1)) = (a / (a + b)) * (b / (a + b)) / (a + b + 1) ∧ a / (a + b) + b / (a + b) = 1) ∧ (0 < (1 - 1 / 365 : ℝ) * (1 - 2 / 365) * (1 - 3 / 365) ∧ (1 - 1 / 365 : ℝ) * (1 - 2 / 365) * (1 - 3 / 365) < 1) ∧ (∀ {n : ℕ}, 1 ≤ n → (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 ∧ 0 < (1 : ℝ) / ((n : ℝ) + 1)))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k n
    have hd : 0 < (n : ℝ) + 1 := by positivity
    constructor
    · field_simp [ne_of_gt hd]
    · exact div_le_div_of_nonneg_right (by linarith) hd.le
  · intro a b ha hb
    have hab : 0 < a + b := add_pos ha hb
    have hab1 : 0 < a + b + 1 := by linarith
    constructor
    · field_simp [ne_of_gt hab, ne_of_gt hab1] <;> ring
    · field_simp [ne_of_gt hab] <;> ring
  · constructor <;> norm_num
  · intro n hn
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd : 0 < (n : ℝ) + 1 := by positivity
    constructor
    · apply (div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)).2
      linarith
    · positivity
