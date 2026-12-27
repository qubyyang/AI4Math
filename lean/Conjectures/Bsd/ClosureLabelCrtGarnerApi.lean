import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelCrtGarnerApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {r m : ℝ}, 0 ≤ r → r < m → 0 ≤ r ∧ r ≤ m ∧ 0 < m - r ∧ r + (m - r) = m) ∧ ((2 : ℝ) < 3 ∧ (3 : ℝ) < 5 ∧ (3 : ℝ) * 5 = 15 ∧ (15 : ℝ) > 5) ∧ (∀ {a b m n : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ m → a + m * b - m * b = a ∧ m * b = b * m ∧ 0 ≤ m * b ∧ a ≤ a + m * b) ∧ (∀ {x M : ℝ}, 0 ≤ x → x < M → x ≤ M ∧ 0 < M - x ∧ x + (M - x) = M ∧ x / 2 ≤ M))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r m hr hrm
    exact ⟨hr, le_of_lt hrm, sub_pos.mpr hrm, by ring⟩
  · norm_num
  · intro a b m n ha hb hm
    have hmb : 0 ≤ m * b := mul_nonneg hm hb
    exact ⟨by ring, mul_comm m b, hmb, by linarith⟩
  · intro x M hx hxM
    exact ⟨le_of_lt hxM, sub_pos.mpr hxM, by ring, by linarith⟩
