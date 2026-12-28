import Mathlib
import Conjectures.Bsd.ClosureHwStepExcessTwoColor

theorem Conjectures.Bsd.ClosureHwSignedCancellationExcess : (∀ (ι : Type) (s : Finset ι) (e1 e2 c1 c2 : ι → ℝ) (r1 r2 cover charge debit N cost error C : ℝ), 0 ≤ C → 0 ≤ cost + error * cover → (∀ i ∈ s, e1 i ≤ c1 i) → (∀ i ∈ s, e2 i ≤ c2 i) → (∑ i ∈ s, c1 i) ≤ C * (cost + error * cover) → (∑ i ∈ s, c2 i) ≤ C * (cost + error * cover) → r1 - cover ≤ charge * (1 + 30 / N) - debit + ∑ i ∈ s, e1 i → r2 - cover ≤ charge * (1 + 30 / N) - debit + ∑ i ∈ s, e2 i → ∃ K : ℝ, 1 ≤ K ∧ K ≤ max 1 C ∧ (∑ i ∈ s, e1 i) ≤ C * (cost + error * cover) ∧ (∑ i ∈ s, e2 i) ≤ C * (cost + error * cover) ∧ r1 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ ∀ K' : ℝ, K ≤ K' → r1 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover)) := by
  intro ι s e1 e2 c1 c2 r1 r2 cover charge debit N cost error C hC hce he1 he2 hc1 hc2 hr1 hr2
  have hsum1 : (∑ i ∈ s, e1 i) ≤ C * (cost + error * cover) :=
    (Finset.sum_le_sum he1).trans hc1
  have hsum2 : (∑ i ∈ s, e2 i) ≤ C * (cost + error * cover) :=
    (Finset.sum_le_sum he2).trans hc2
  have hCK : C * (cost + error * cover) ≤ max 1 C * (cost + error * cover) :=
    mul_le_mul_of_nonneg_right (le_max_right 1 C) hce
  refine ⟨max 1 C, le_max_left 1 C, le_rfl, hsum1, hsum2, by linarith, by linarith, ?_⟩
  intro K' hK'
  have hKK' : max 1 C * (cost + error * cover) ≤ K' * (cost + error * cover) :=
    mul_le_mul_of_nonneg_right hK' hce
  exact ⟨by linarith, by linarith⟩
