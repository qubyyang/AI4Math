import Mathlib

theorem Conjectures.MolsTen.AdaptiveComputationHaltingBound : (∀ (n : ℕ) (p h : Fin n → ℝ) (M : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i ≤ 1 → (∀ i, h i ≤ M) → 0 ≤ M → (∑ i, p i) + (1 - ∑ i, p i) = 1 ∧ 0 ≤ 1 - ∑ i, p i ∧ ∑ i, p i * h i ≤ M ∧ 0 ≤ ∑ i, p i * (M - h i)) := by
  intro n p h M hp hsum hh hM
  refine ⟨by ring, by linarith, ?_, ?_⟩
  · calc
      ∑ i, p i * h i ≤ ∑ i, p i * M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i) (hp i)
      _ = (∑ i, p i) * M := (Finset.sum_mul Finset.univ p M).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hsum hM
      _ = M := one_mul M
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sub_nonneg.mpr (hh i))
