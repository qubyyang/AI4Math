import Mathlib

theorem Conjectures.MolsTen.LsmCompactionGeometricBound : (∀ (s r : ℝ) (n : ℕ), 0 ≤ s → 1 < r → ∑ i ∈ Finset.range n, s * r ^ i = s * (r ^ n - 1) / (r - 1) ∧ s ≤ ∑ i ∈ Finset.range (n + 1), s * r ^ i ∧ ∑ i ∈ Finset.range n, s * r ^ i ≤ s * r ^ n / (r - 1)) := by
  intro s r n hs hr
  have hsum : ∑ i ∈ Finset.range n, s * r ^ i = s * (r ^ n - 1) / (r - 1) := by
    rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hr), mul_div_assoc]
  refine ⟨hsum, ?_, ?_⟩
  · have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
    simpa using Finset.single_le_sum
      (fun i _ => mul_nonneg hs (pow_nonneg (by linarith : 0 ≤ r) i)) h0
  · rw [hsum]
    exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hr.le)
