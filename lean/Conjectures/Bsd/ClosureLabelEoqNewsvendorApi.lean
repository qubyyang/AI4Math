import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelEoqNewsvendorApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {r : ℝ}, 0 < r → (r + 1 / r) / 2 - 1 = (r - 1) ^ 2 / (2 * r) ∧ 1 ≤ (r + 1 / r) / 2) ∧ (∀ {cu co : ℝ}, 0 < cu → 0 < co → cu / (cu + co) + co / (cu + co) = 1 ∧ (cu / (cu + co)) / (co / (cu + co)) = cu / co ∧ 0 < cu / (cu + co) ∧ cu / (cu + co) < 1) ∧ (∀ {i s d : ℝ}, i ≤ s → 0 ≤ d → i + (s - i) = s ∧ s - d ≤ s ∧ s - (s - d) = d) ∧ (∀ {k d q h : ℝ}, k * d / q = h * q / 2 → k * d / q + h * q / 2 = h * q ∧ k * d / q + h * q / 2 = 2 * (k * d / q)))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have hgap : (r + 1 / r) / 2 - 1 = (r - 1) ^ 2 / (2 * r) := by
      field_simp [ne_of_gt hr] <;> ring
    refine ⟨hgap, sub_nonneg.mp ?_⟩
    rw [hgap]
    positivity
  · intro cu co hcu hco
    have hsum : 0 < cu + co := add_pos hcu hco
    refine ⟨?_, ?_, div_pos hcu hsum, (div_lt_iff₀ hsum).2 ?_⟩
    · rw [← add_div, div_self (ne_of_gt hsum)]
    · apply (div_eq_iff (ne_of_gt (div_pos hco hsum))).2
      field_simp [ne_of_gt hco, ne_of_gt hsum] <;> ring
    · linarith
  · intro i s d _ hd
    exact ⟨by ring, by linarith, by ring⟩
  · intro k d q h heq
    constructor
    · rw [heq]
      ring
    · rw [← heq]
      ring
