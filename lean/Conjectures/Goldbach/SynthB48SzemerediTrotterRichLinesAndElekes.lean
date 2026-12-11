import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.SynthB48SzemerediTrotterRichLinesAndElekes : (letI := Classical.propDecidable;
∀ (C_ST P L k A s m : ℝ),
  0 < C_ST → 0 < P → 0 < L → 2 * C_ST ≤ k → 1 ≤ A → 0 < s → 0 < m →
  ((k * L ≤ C_ST * (P ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) + P + L)) →
    L ≤ 4 * C_ST * P / k + (4 * C_ST) ^ 3 * P ^ 2 / k ^ 3) ∧
  ((A ^ 3 ≤ 3 * C_ST * (s * m) ^ ((2 : ℝ) / 3) * (A ^ 2) ^ ((2 : ℝ) / 3)) →
    (3 * C_ST) ^ (-(3 : ℝ) / 4) * A ^ ((5 : ℝ) / 4) ≤ max s m)) := by
  intro C_ST P L k A s m hC hP hL hk hA hs hm
  constructor
  · intro hInc
    have hkPos : 0 < k := by linarith
    have hAbsorb : k * L / 2 ≤
        C_ST * (P ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) + C_ST * P := by
      nlinarith only [hInc, mul_le_mul_of_nonneg_right hk hL.le]
    by_cases hLinear : k * L ≤ 4 * C_ST * P
    · exact le_add_of_le_of_nonneg ((le_div_iff₀ hkPos).2 (by simpa [mul_comm] using hLinear))
        (by positivity)
    · have hThird : L ^ ((2 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) = L := by
        rw [← Real.rpow_add hL, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
      have hMain : k * L ≤ 4 * C_ST * (P ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) := by
        linarith only [hAbsorb, lt_of_not_ge hLinear]
      have hRoot : L ^ ((1 : ℝ) / 3) ≤ (4 * C_ST / k) * P ^ ((2 : ℝ) / 3) := by
        have hMul : L ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) ≤
            (4 * C_ST / k * P ^ ((2 : ℝ) / 3)) * L ^ ((2 : ℝ) / 3) := by
          rw [mul_comm (L ^ ((1 : ℝ) / 3)), hThird, div_mul_eq_mul_div, div_mul_eq_mul_div]
          apply (le_div_iff₀ hkPos).2
          simpa only [mul_comm L k, mul_assoc] using hMain
        exact le_of_mul_le_mul_right hMul (Real.rpow_pos_of_pos hL _)
      have hLCube : (L ^ ((1 : ℝ) / 3)) ^ 3 = L := by
        rw [← Real.rpow_ofNat (L ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hL.le]
        norm_num
      have hPCube : (P ^ ((2 : ℝ) / 3)) ^ 3 = P ^ 2 := by
        rw [← Real.rpow_ofNat (P ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hP.le]
        norm_num
      have hCube := pow_le_pow_left₀ (Real.rpow_nonneg hL.le _) hRoot 3
      rw [hLCube, mul_pow, div_pow, hPCube] at hCube
      apply le_trans hCube
      rw [div_mul_eq_mul_div]
      exact le_add_of_nonneg_left (by positivity)
  · intro hInc
    have hApos : 0 < A := by linarith
    have hCpos : 0 < 3 * C_ST := by positivity
    have hAterm : A ^ ((5 : ℝ) / 3) * (A ^ 2) ^ ((2 : ℝ) / 3) = A ^ 3 := by
      rw [← Real.rpow_ofNat A 2, ← Real.rpow_mul hApos.le, ← Real.rpow_add hApos]
      norm_num
    have hReduced : A ^ ((5 : ℝ) / 3) / (3 * C_ST) ≤ (s * m) ^ ((2 : ℝ) / 3) := by
      apply (div_le_iff₀ hCpos).2
      have hMul : A ^ ((5 : ℝ) / 3) * (A ^ 2) ^ ((2 : ℝ) / 3) ≤
          ((s * m) ^ ((2 : ℝ) / 3) * (3 * C_ST)) * (A ^ 2) ^ ((2 : ℝ) / 3) := by
        rw [hAterm, mul_comm ((s * m) ^ ((2 : ℝ) / 3))]
        exact hInc
      exact le_of_mul_le_mul_right hMul (Real.rpow_pos_of_pos (pow_pos hApos 2) _)
    have hMax : s * m ≤ (max s m) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (le_max_left s m) (le_max_right s m) hm.le (hs.le.trans (le_max_left s m))
    have hMaxNonneg : 0 ≤ max s m := hs.le.trans (le_max_left s m)
    have hBound := Real.rpow_le_rpow (by positivity : 0 ≤ A ^ ((5 : ℝ) / 3) / (3 * C_ST))
      (hReduced.trans (Real.rpow_le_rpow (mul_nonneg hs.le hm.le) hMax (by norm_num)))
      (by norm_num : 0 ≤ (3 : ℝ) / 4)
    rw [Real.div_rpow (Real.rpow_nonneg hApos.le _) hCpos.le, ← Real.rpow_mul hApos.le,
      ← Real.rpow_mul (pow_nonneg hMaxNonneg 2), ← Real.rpow_ofNat (max s m) 2,
      ← Real.rpow_mul hMaxNonneg] at hBound
    norm_num at hBound
    rw [show (-(3 : ℝ) / 4) = -(3 / 4) by ring, Real.rpow_neg hCpos.le, ← div_eq_inv_mul]
    simpa only [le_max_iff] using hBound
