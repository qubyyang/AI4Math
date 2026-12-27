import Mathlib

theorem Conjectures.MolsTen.GradientClippingNormScalingBound : (∀ (n : ℕ) (g h : Fin n → ℝ) (s C : ℝ), 0 ≤ s → s ≤ 1 → ∑ i, g i ^ 2 ≤ C ^ 2 → ∑ i, (s * g i) ^ 2 = s ^ 2 * ∑ i, g i ^ 2 ∧ ∑ i, (s * g i) ^ 2 ≤ ∑ i, g i ^ 2 ∧ ∑ i, (s * g i) ^ 2 ≤ C ^ 2 ∧ ∑ i, (s * g i) * h i = s * ∑ i, g i * h i ∧ ∑ i, s * g i = s * ∑ i, g i ∧ (∀ i, |s * g i| ≤ |g i|)) := by
  intro n g h s C hs0 hs1 hC
  have h1 : ∑ i, (s * g i) ^ 2 = s ^ 2 * ∑ i, g i ^ 2 := by
    simp [mul_pow, Finset.mul_sum]
  have h2 : ∑ i, (s * g i) ^ 2 ≤ ∑ i, g i ^ 2 := by
    rw [h1]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have hg0 : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (g i)
    nlinarith
  have h3 : ∑ i, (s * g i) ^ 2 ≤ C ^ 2 := le_trans h2 hC
  have h4 : ∑ i, (s * g i) * h i = s * ∑ i, g i * h i := by
    simp [mul_assoc, Finset.mul_sum]
  have h5 : ∑ i, s * g i = s * ∑ i, g i := by
    simp [Finset.mul_sum]
  have h6 : ∀ i, |s * g i| ≤ |g i| := by
    intro i
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (abs_nonneg (g i)) hs1
  exact ⟨h1, h2, h3, h4, h5, h6⟩
