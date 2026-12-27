import Mathlib

theorem Conjectures.MolsTen.BatchNormalizationVarianceIdentity : (∀ (n : ℕ) (x : Fin n → ℝ) (mu s : ℝ), 0 < n → mu = (∑ i, x i) / n → 0 < s → ∑ i, (x i - mu) = 0 ∧ ∑ i, (x i - mu) ^ 2 = (∑ i, x i ^ 2) - n * mu ^ 2 ∧ ∑ i, (x i - mu) / s = 0 ∧ ∑ i, ((x i - mu) / s) ^ 2 = (∑ i, (x i - mu) ^ 2) / s ^ 2 ∧ ∑ i, (x i - mu + s) = n * s) := by
  intro n x mu s hn hmu hs
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum : ∑ i, x i = (n : ℝ) * mu := by
    rw [hmu]
    field_simp [hn']
  have h1 : ∑ i, (x i - mu) = 0 := by
    simp [Finset.sum_sub_distrib, hsum]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · have hsq : ∀ i : Fin n, (x i - mu) ^ 2 = x i ^ 2 - 2 * mu * x i + mu ^ 2 := by
      intro i; ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp
    ring
  · rw [← Finset.sum_div, h1, zero_div]
  · simp [div_pow, ← Finset.sum_div]
  · simp [Finset.sum_add_distrib, h1]
