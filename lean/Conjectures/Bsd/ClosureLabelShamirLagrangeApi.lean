import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelShamirLagrangeApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {x : ℝ}, (x - 1) * (x - 2) / 2 + (-x * (x - 2)) + x * (x - 1) / 2 = 1 ∧ 0 * ((x - 1) * (x - 2) / 2) + 1 * (-x * (x - 2)) + 2 * (x * (x - 1) / 2) = x ∧ 0 * ((x - 1) * (x - 2) / 2) + 1 * (-x * (x - 2)) + 4 * (x * (x - 1) / 2) = x ^ 2) ∧ (∀ {s a : ℝ}, 2 * (s + a) - (s + 2 * a) = s ∧ (s + 2 * a) - (s + a) = a ∧ ((s + a) + (s + 2 * a)) / 2 = s + 3 * a / 2) ∧ (∀ {s a b : ℝ}, 3 * (s + a + b) - 3 * (s + 2 * a + 4 * b) + (s + 3 * a + 9 * b) = s ∧ (3 : ℝ) - 3 + 1 = 1 ∧ (3 : ℝ) * 1 - 3 * 2 + 1 * 3 = 0 ∧ (3 : ℝ) * 1 - 3 * 4 + 1 * 9 = 0) ∧ (∀ {s a x y : ℝ}, x ≠ 0 → y = s + a * x → a = (y - s) / x ∧ (∀ s' : ℝ, ∃ a' : ℝ, y = s' + a' * x) ∧ (∀ s1 s2 a1 a2 : ℝ, s1 + a1 * x = y → s2 + a2 * x = y → s1 - s2 = (a2 - a1) * x)))) := by
  intro R ringR metricR α β measurableα measurableβ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨by ring, by ring, by ring⟩
  · intro s a
    exact ⟨by ring, by ring, by ring⟩
  · intro s a b
    exact ⟨by ring, by norm_num, by norm_num, by norm_num⟩
  · intro s a x y hx hy
    refine ⟨?_, ?_, ?_⟩
    · apply (eq_div_iff hx).2
      rw [hy]
      ring
    · intro s'
      refine ⟨(y - s') / x, ?_⟩
      have hmul : ((y - s') / x) * x = y - s' := (eq_div_iff hx).1 rfl
      rw [hmul]
      ring
    · intro s1 s2 a1 a2 h1 h2
      calc
        s1 - s2 = (s1 + a1 * x) - (s2 + a2 * x) + (a2 - a1) * x := by ring
        _ = (a2 - a1) * x := by rw [h1, h2, sub_self, zero_add]
