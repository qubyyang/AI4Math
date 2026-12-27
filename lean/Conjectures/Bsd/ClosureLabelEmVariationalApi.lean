import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open scoped BigOperators

theorem Conjectures.Bsd.ClosureLabelEmVariationalApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] {q p : α → ℝ}, (∀ i, 0 < q i) → (∀ i, 0 < p i) → (∑ i, q i) = 1 → (∑ i, p i) = 1 → 0 ≤ ∑ i, q i * Real.log (q i / p i) ∧ (∑ i, q i * Real.log (p i / q i)) ≤ 0 ∧ (∑ i, q i * Real.log (p i)) ≤ ∑ i, q i * Real.log (q i) ∧ 0 ≤ (∑ i, q i * Real.log (q i / p i)) + ∑ i, p i * Real.log (p i / q i)) ∧ (∀ [Fintype α] {q r : α → ℝ}, (∀ i, 0 < q i) → (∀ i, 0 < r i) → (∑ i, q i) = 1 → 0 < ∑ i, r i → (∑ i, q i * Real.log (r i / q i)) ≤ Real.log (∑ i, r i) ∧ Real.log (∑ i, r i) - (∑ i, q i * Real.log (r i / q i)) = ∑ i, q i * Real.log (q i / (r i / ∑ j, r j)) ∧ 0 ≤ Real.log (∑ i, r i) - ∑ i, q i * Real.log (r i / q i)) ∧ (∀ [Fintype α] {q r r' : α → ℝ}, (∀ i, 0 < q i) → (∀ i, 0 < r i) → (∀ i, 0 < r' i) → (∑ i, q i) = 1 → 0 < ∑ i, r i → 0 < ∑ i, r' i → (∀ i, q i = r i / ∑ j, r j) → (∑ i, q i * Real.log (r i / q i)) = Real.log (∑ i, r i) ∧ Real.log (∑ i, r' i) - Real.log (∑ i, r i) = ((∑ i, q i * Real.log (r' i / q i)) - ∑ i, q i * Real.log (r i / q i)) + ∑ i, q i * Real.log (q i / (r' i / ∑ j, r' j)) ∧ ((∑ i, q i * Real.log (r i / q i)) ≤ ∑ i, q i * Real.log (r' i / q i) → Real.log (∑ i, r i) ≤ Real.log (∑ i, r' i))) ∧ (∀ [Fintype α] {r : α → ℝ}, (∀ i, 0 < r i) → 0 < ∑ i, r i → (∑ i, (r i / ∑ j, r j) * Real.log (r i / (r i / ∑ j, r j))) = Real.log (∑ i, r i) ∧ ∀ {q : α → ℝ}, (∀ i, 0 < q i) → (∑ i, q i) = 1 → (∑ i, q i * Real.log (r i / q i)) ≤ ∑ i, (r i / ∑ j, r j) * Real.log (r i / (r i / ∑ j, r j))))) := by
  intro R _ _ α β _ _
  have logRatio [Fintype α] (w x y : α → ℝ)
      (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
      (∑ i, w i * Real.log (x i / y i)) =
        (∑ i, w i * Real.log (x i)) - (∑ i, w i * Real.log (y i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_div (hx i).ne' (hy i).ne', mul_sub]
  have negBound [Fintype α] (q p : α → ℝ)
      (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i)
      (hqsum : (∑ i, q i) = 1) (hpsum : (∑ i, p i) = 1) :
      (∑ i, q i * Real.log (p i / q i)) ≤ 0 := by
    calc
      (∑ i, q i * Real.log (p i / q i)) ≤ ∑ i, (p i - q i) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          q i * Real.log (p i / q i) ≤ q i * (p i / q i - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (hp i) (hq i))) (hq i).le
          _ = p i - q i := by rw [mul_sub, mul_div_cancel₀ _ (hq i).ne', mul_one]
      _ = 0 := by rw [Finset.sum_sub_distrib, hpsum, hqsum, sub_self]
  have klNonneg [Fintype α] (q p : α → ℝ)
      (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i)
      (hqsum : (∑ i, q i) = 1) (hpsum : (∑ i, p i) = 1) :
      0 ≤ ∑ i, q i * Real.log (q i / p i) := by
    have h := negBound q p hq hp hqsum hpsum
    rw [logRatio q p q hp hq] at h
    rw [logRatio q q p hq hp]
    linarith only [h]
  have normSum [Fintype α] (r : α → ℝ) (ht : 0 < ∑ i, r i) :
      (∑ i, r i / ∑ j, r j) = 1 := by
    rw [← Finset.sum_div, div_self ht.ne']
  have gap [Fintype α] (q r : α → ℝ)
      (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
      (hs : (∑ i, q i) = 1) (ht : 0 < ∑ i, r i) :
      Real.log (∑ i, r i) - (∑ i, q i * Real.log (r i / q i)) =
        ∑ i, q i * Real.log (q i / (r i / ∑ j, r j)) := by
    calc
      _ = (∑ i, q i * Real.log (∑ j, r j)) -
          (∑ i, q i * Real.log (r i / q i)) := by
        rw [← Finset.sum_mul Finset.univ q (Real.log (∑ j, r j)), hs, one_mul]
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Real.log_div (hr i).ne' (hq i).ne',
          Real.log_div (hq i).ne' (div_pos (hr i) ht).ne',
          Real.log_div (hr i).ne' ht.ne']
        ring
  have lowerBound [Fintype α] (q r : α → ℝ)
      (hq : ∀ i, 0 < q i) (hr : ∀ i, 0 < r i)
      (hs : (∑ i, q i) = 1) (ht : 0 < ∑ i, r i) :
      0 ≤ Real.log (∑ i, r i) - ∑ i, q i * Real.log (r i / q i) := by
    rw [gap q r hq hr hs ht]
    exact klNonneg q (fun i => r i / ∑ j, r j) hq
      (fun i => div_pos (hr i) ht) hs (normSum r ht)
  have atNormalized [Fintype α] (q r : α → ℝ)
      (hr : ∀ i, 0 < r i) (hs : (∑ i, q i) = 1)
      (he : ∀ i, q i = r i / ∑ j, r j) :
      (∑ i, q i * Real.log (r i / q i)) = Real.log (∑ i, r i) := by
    calc
      _ = ∑ i, q i * Real.log (∑ j, r j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he i, div_div_cancel₀ (hr i).ne']
      _ = _ := by
        rw [← Finset.sum_mul Finset.univ q (Real.log (∑ j, r j)), hs, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ q p hq hp hqs hps
    have hqp := klNonneg q p hq hp hqs hps
    have hpq := klNonneg p q hp hq hps hqs
    have hneg := negBound q p hq hp hqs hps
    refine ⟨hqp, hneg, ?_, add_nonneg hqp hpq⟩
    rw [logRatio q p q hp hq] at hneg
    exact sub_nonpos.mp hneg
  · intro _ q r hq hr hs ht
    have h := lowerBound q r hq hr hs ht
    exact ⟨sub_nonneg.mp h, gap q r hq hr hs ht, h⟩
  · intro _ q r r' hq hr hr' hs _ ht' he
    have heq := atNormalized q r hr hs he
    have hgap := gap q r' hq hr' hs ht'
    have hbound := sub_nonneg.mp (lowerBound q r' hq hr' hs ht')
    refine ⟨heq, ?_, ?_⟩
    · linarith only [heq, hgap]
    · intro h
      rw [← heq]
      exact h.trans hbound
  · intro _ r hr ht
    have heq := atNormalized (fun i => r i / ∑ j, r j) r hr (normSum r ht)
      (fun _ => rfl)
    refine ⟨heq, ?_⟩
    intro q hq hs
    rw [heq]
    exact sub_nonneg.mp (lowerBound q r hq hr hs ht)
