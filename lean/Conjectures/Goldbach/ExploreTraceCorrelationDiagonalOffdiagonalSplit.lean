import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreTraceCorrelationDiagonalOffdiagonalSplit : (letI := Classical.propDecidable;
∀ (M N : Finset ℕ) (β : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (Δ_off : ℝ),
  0 ≤ Δ_off →
  (∀ m ∈ M, ∀ n ∈ N, ‖K m n‖ ≤ 1) →
  (∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ ≤ Δ_off) →
  (∑ n₁ ∈ N, ∑ n₂ ∈ N, ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖) ≤
    (M.card : ℝ) * (∑ n ∈ N, ‖β n‖ ^ 2) + Δ_off * (∑ n ∈ N, ‖β n‖) ^ 2) := by
  intro M N β K Δ_off hΔ hK hoff
  have hterm : ∀ n₁ ∈ N, ∀ n₂ ∈ N,
      ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ ≤
      (if n₁ = n₂ then (M.card : ℝ) * ‖β n₁‖ ^ 2 else 0) + Δ_off * (‖β n₁‖ * ‖β n₂‖) := by
    intro n₁ hn₁ n₂ hn₂
    by_cases h : n₁ = n₂
    · subst h
      simp only [↓reduceIte]
      have hdiag : ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₁)‖ ≤ (M.card : ℝ) := by
        calc ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₁)‖
            ≤ ∑ m ∈ M, ‖K m n₁ * starRingEnd ℂ (K m n₁)‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ M, (1 : ℝ) := by
              refine Finset.sum_le_sum fun m hm => ?_
              rw [norm_mul, Complex.norm_conj]
              have h1 := hK m hm n₁ hn₁
              nlinarith [norm_nonneg (K m n₁)]
          _ = (M.card : ℝ) := by simp
      have h1 : ‖β n₁‖ * ‖β n₁‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₁)‖ ≤
          (M.card : ℝ) * ‖β n₁‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hdiag (mul_nonneg (norm_nonneg (β n₁)) (norm_nonneg (β n₁)))
        linarith [show ‖β n₁‖ * ‖β n₁‖ * (M.card : ℝ) = (M.card : ℝ) * ‖β n₁‖ ^ 2 by ring]
      have h2 : 0 ≤ Δ_off * (‖β n₁‖ * ‖β n₁‖) := by positivity
      linarith
    · simp only [h, ↓reduceIte, zero_add]
      have ho := hoff n₁ hn₁ n₂ hn₂ h
      have := mul_le_mul_of_nonneg_left ho (mul_nonneg (norm_nonneg (β n₁)) (norm_nonneg (β n₂)))
      linarith [show ‖β n₁‖ * ‖β n₂‖ * Δ_off = Δ_off * (‖β n₁‖ * ‖β n₂‖) by ring]
  calc ∑ n₁ ∈ N, ∑ n₂ ∈ N, ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖
      ≤ ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          ((if n₁ = n₂ then (M.card : ℝ) * ‖β n₁‖ ^ 2 else 0) + Δ_off * (‖β n₁‖ * ‖β n₂‖)) :=
        Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hterm n₁ hn₁ n₂ hn₂
    _ = (∑ n₁ ∈ N, ∑ n₂ ∈ N, if n₁ = n₂ then (M.card : ℝ) * ‖β n₁‖ ^ 2 else 0) +
        (∑ n₁ ∈ N, ∑ n₂ ∈ N, Δ_off * (‖β n₁‖ * ‖β n₂‖)) := by
        simp only [Finset.sum_add_distrib]
    _ = (M.card : ℝ) * (∑ n ∈ N, ‖β n‖ ^ 2) + Δ_off * (∑ n ∈ N, ‖β n‖) ^ 2 := by
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
          simp [hn₁]
        · rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ => by ring
