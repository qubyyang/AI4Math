import Mathlib

theorem Conjectures.Goldbach.AnfMinpGranvillePartitionParitySqueeze : (∀ n p : ℕ,
  8 ≤ n → p.Prime → p ≤ 2 * n → (2 * n - p).Prime →
  p % 2 = (2 * n - p) % 2 ∧ p + 2 ≤ 2 * n ∧ (2 * n - p) + 2 ≤ 2 * n ∧ 2 ≤ 2 * n - p) := by
  intro n p _ hp hle hq
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ 2 * n - p := hq.two_le
  refine ⟨?_, ?_, ?_, hq2⟩
  · omega
  · omega
  · omega
