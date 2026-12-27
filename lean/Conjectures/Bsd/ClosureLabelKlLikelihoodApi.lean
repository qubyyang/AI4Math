import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped BigOperators

theorem Conjectures.Bsd.ClosureLabelKlLikelihoodApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 < p i) → ∑ i, q i = 1 → ∑ i, p i * (q i / p i) = 1) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 < q i) → ∑ i, p i = 1 → ∑ i, q i * (p i / q i) = 1) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → 0 ≤ ∑ i, p i * Real.log (p i / q i)) ∧ (∀ [Fintype α] {p : α → ℝ}, (∀ i, 0 < p i) → ∑ i, p i * Real.log (p i / p i) = 0) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, 0 < q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → -∑ i, p i * Real.log (p i) ≤ -∑ i, p i * Real.log (q i)))) := by
  intro R instRing instMetric α β instα instβ
  have kl_nonneg [Fintype α] {p q : α → ℝ}
      (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
      (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) :
      0 ≤ ∑ i, p i * Real.log (p i / q i) := by
    have term_le (i : α) : p i - q i ≤ p i * Real.log (p i / q i) := by
      by_cases hz : p i = 0
      · simpa [hz] using (neg_nonpos.mpr (hq i).le)
      · have hlog := Real.log_le_sub_one_of_pos
          (div_pos (hq i) (lt_of_le_of_ne (hp i) (Ne.symm hz)))
        have hmul := mul_le_mul_of_nonneg_left hlog (hp i)
        rw [mul_sub, mul_div_cancel₀ (q i) hz, mul_one,
          Real.log_div (hq i).ne' hz] at hmul
        rw [Real.log_div hz (hq i).ne']
        linarith only [hmul]
    calc
      0 = ∑ i, (p i - q i) := by
        rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
      _ ≤ ∑ i, p i * Real.log (p i / q i) :=
        Finset.sum_le_sum (fun i _ => term_le i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro inst p q hp hq_sum
    calc
      (∑ i, p i * (q i / p i)) = ∑ i, q i :=
        Finset.sum_congr rfl (fun i _ => mul_div_cancel₀ (q i) (hp i).ne')
      _ = 1 := hq_sum
  · intro inst p q hq hp_sum
    calc
      (∑ i, q i * (p i / q i)) = ∑ i, p i :=
        Finset.sum_congr rfl (fun i _ => mul_div_cancel₀ (p i) (hq i).ne')
      _ = 1 := hp_sum
  · intro inst p q hp hq hp_sum hq_sum
    exact kl_nonneg hp hq hp_sum hq_sum
  · intro inst p hp
    simp only [Real.log_div_self, mul_zero, Finset.sum_const_zero]
  · intro inst p q hp hq hp_sum hq_sum
    have hsum : (∑ i, p i * Real.log (p i / q i)) =
        (∑ i, p i * Real.log (p i)) - (∑ i, p i * Real.log (q i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hz : p i = 0
      · simp [hz]
      · rw [Real.log_div hz (hq i).ne', mul_sub]
    have h := kl_nonneg hp hq hp_sum hq_sum
    rw [hsum] at h
    linarith only [h]
