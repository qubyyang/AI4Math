import Mathlib

theorem Conjectures.MolsTen.HuffmanKraftExpectedLengthBound : (∀ (n : ℕ) (p l : Fin n → ℝ) (k : Fin n → ℕ) (L c : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, 0 ≤ l i) → (∀ i, l i ≤ L) → ∑ i, (1 / 2 : ℝ) ^ k i ≤ 1 → 0 ≤ c → ∑ i, p i * (1 / 2 : ℝ) ^ k i ≤ 1 ∧ 0 ≤ ∑ i, p i * l i ∧ ∑ i, p i * l i ≤ L ∧ ∑ i, ∑ j, p i * p j * (l i + l j) = 2 * ∑ i, p i * l i ∧ ∑ i, p i * (L - l i) = L - ∑ i, p i * l i ∧ c * ∑ i, (1 / 2 : ℝ) ^ k i ≤ c) := by
  intro n p l k L c hp hpsum hl hL hk hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc ∑ i, p i * (1 / 2 : ℝ) ^ k i
        ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (hp i)
      _ = ∑ i, p i := by simp
      _ = 1 := hpsum
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hl i)
  · calc ∑ i, p i * l i
        ≤ ∑ i, p i * L := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hL i) (hp i)
      _ = (∑ i, p i) * L := by rw [← Finset.sum_mul]
      _ = L := by rw [hpsum, one_mul]
  · have h : ∑ i, ∑ j, p i * p j * (l i + l j) =
        ∑ i, ∑ j, (p i * l i) * p j + ∑ i, ∑ j, p i * (p j * l j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    have h1 : ∑ i, ∑ j, (p i * l i) * p j = ∑ i, p i * l i := by
      simp [← Finset.mul_sum, hpsum]
    have h2 : ∑ i, ∑ j, p i * (p j * l j) = ∑ i, p i * l i := by
      simp [← Finset.mul_sum, ← Finset.sum_mul, hpsum]
    rw [h1, h2]
    ring
  · calc ∑ i, p i * (L - l i)
        = ∑ i, (p i * L - p i * l i) := by
          refine Finset.sum_congr rfl fun i _ => mul_sub _ _ _
      _ = ∑ i, p i * L - ∑ i, p i * l i := Finset.sum_sub_distrib _ _
      _ = (∑ i, p i) * L - ∑ i, p i * l i := by rw [← Finset.sum_mul]
      _ = L - ∑ i, p i * l i := by rw [hpsum, one_mul]
  · exact mul_le_of_le_one_right hc hk
