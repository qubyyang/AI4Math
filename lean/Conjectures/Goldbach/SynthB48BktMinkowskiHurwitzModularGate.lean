import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.SynthB48BktMinkowskiHurwitzModularGate : (letI := Classical.propDecidable;
∀ (p q : ℕ) (b : ℤ) (a s m c delta eps alpha : ℝ),
  Nat.Prime p → 5 ≤ p → 1 ≤ q → 1 ≤ a → a ≤ s → a ≤ m → 0 < c → 0 < delta → 0 < eps →
  (c * a ^ (1 + delta) ≤ max s m) →
  (|alpha - (b : ℝ) / (q : ℝ)| ≤ 1 / (Real.sqrt 5 * (q : ℝ) ^ 2)) →
  let U : ℝ := Real.sqrt (p : ℝ) + eps;
  (c * a ^ (2 + delta) ≤ s * m) ∧
  (4 * (p : ℝ) < 4 * U * U) ∧
  ((1 : ℝ) / (20 * (q : ℝ) ^ 2) < (1 : ℝ) / (2 * (q : ℝ) ^ 2) - |alpha - (b : ℝ) / (q : ℝ)|)) := by
  intro p q b a s m c delta eps alpha _ _ hq ha has ham _ _ heps hbkt hhurwitz
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  constructor
  · calc
      c * a ^ (2 + delta) = c * a ^ (1 + delta) * a := by
        rw [show (2 : ℝ) + delta = (1 + delta) + 1 by ring,
          Real.rpow_add_one ha_pos.ne', mul_assoc]
      _ ≤ max s m * a := mul_le_mul_of_nonneg_right hbkt ha_pos.le
      _ ≤ s * m := by
        rcases le_total s m with h | h
        · rw [max_eq_right h, mul_comm m a]
          exact mul_le_mul_of_nonneg_right has (ha_pos.le.trans ham)
        · rw [max_eq_left h]
          exact mul_le_mul_of_nonneg_left ham (ha_pos.le.trans has)
  constructor
  · have hp : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
    have hsqrt := Real.sqrt_nonneg (p : ℝ)
    have hsquare := Real.sq_sqrt hp
    nlinarith [mul_nonneg hsqrt heps.le, sq_pos_of_pos heps]
  · have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq
    have hsqrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt_bound : (20 / 9 : ℝ) < Real.sqrt 5 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hrecip : 1 / Real.sqrt 5 < (9 / 20 : ℝ) := by
      apply (div_lt_iff₀ hsqrt_pos).2
      linarith
    have herror : |alpha - (b : ℝ) / (q : ℝ)| < (9 / 20 : ℝ) / (q : ℝ) ^ 2 := by
      rw [div_mul_eq_div_div] at hhurwitz
      exact hhurwitz.trans_lt (div_lt_div_of_pos_right hrecip (pow_pos hq_pos 2))
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    have hmargin : (1 / 2 : ℝ) / (q : ℝ) ^ 2 - (1 / 20 : ℝ) / (q : ℝ) ^ 2 =
        (9 / 20 : ℝ) / (q : ℝ) ^ 2 := by
      rw [← sub_div]
      norm_num
    linarith
