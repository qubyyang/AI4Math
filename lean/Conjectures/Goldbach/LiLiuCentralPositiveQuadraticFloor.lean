import Mathlib

theorem Conjectures.Goldbach.LiLiuCentralPositiveQuadraticFloor : (∀ x M t w : ℝ,
  0 < M → |x| ≤ M → |x - t| ≤ M → 0 ≤ t → 0 ≤ w →
  (x ^ 2 + M * x) / (2 * M) ≤ max x 0 ∧
  ((x - t) ^ 2 + M * (x - t)) / (2 * M) ≤ max (x - t) 0 ∧
  max x 0 - t ≤ max (x - t) 0 ∧
  max (x - t) 0 ≤ max x 0 ∧
  w * ((x ^ 2 + M * x) / (2 * M)) ≤ w * max x 0 ∧
  x ^ 2 / (2 * M) ≤ max x 0 + M / 2 ∧
  (x ^ 2 + M * x) / (2 * M) = x / 2 + x ^ 2 / (2 * M) ∧
  max x 0 ≤ |x| ∧
  max (x - t) 0 ≤ |x| + t) := by
  intro x M t w hM hx hxt ht hw
  have hd : 0 < 2 * M := by positivity
  have floor_bound (y : ℝ) (hy : |y| ≤ M) :
      (y ^ 2 + M * y) / (2 * M) ≤ max y 0 := by
    have hyb := abs_le.mp hy
    apply (div_le_iff₀ hd).2
    by_cases hy0 : 0 ≤ y
    · rw [max_eq_left hy0]
      have hp := mul_nonneg hy0 (sub_nonneg.mpr hyb.2)
      nlinarith only [hp]
    · have hny : y ≤ 0 := le_of_not_ge hy0
      rw [max_eq_right hny]
      have hp := mul_nonneg (neg_nonneg.mpr hny)
        (show 0 ≤ M + y by linarith only [hyb.1])
      nlinarith only [hp]
  have hfloor := floor_bound x hx
  have hshift := floor_bound (x - t) hxt
  have hleft : max x 0 - t ≤ max (x - t) 0 := by
    apply (sub_le_iff_le_add).2
    apply max_le
    · have h := le_max_left (x - t) (0 : ℝ)
      linarith only [h]
    · have h := le_max_right (x - t) (0 : ℝ)
      linarith only [h, ht]
  have hright : max (x - t) 0 ≤ max x 0 := by
    apply max_le
    · have h := le_max_left x (0 : ℝ)
      linarith only [h, ht]
    · exact le_max_right x 0
  have habs : max x 0 ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)
  refine ⟨hfloor, hshift, hleft, hright, mul_le_mul_of_nonneg_left hfloor hw,
    ?_, ?_, habs, ?_⟩
  · have hsq : x ^ 2 / (2 * M) ≤ M / 2 := by
      apply (div_le_iff₀ hd).2
      obtain ⟨hl, hu⟩ := abs_le.mp hx
      have hp := mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ M + x by linarith only [hl])
      nlinarith only [hp]
    have hzero := le_max_right x (0 : ℝ)
    linarith only [hsq, hzero]
  · have hne : M ≠ 0 := ne_of_gt hM
    field_simp [hne] <;> ring
  · have h := le_trans hright habs
    linarith only [h, ht]
