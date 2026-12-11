import Mathlib.Analysis.SpecialFunctions.Log.Basic

theorem Conjectures.Goldbach.SynthB48LittlewoodS1WindowSuperlogDamping : (letI := Classical.propDecidable;
∀ (S1 : ℝ → ℝ) (C_L T H : ℝ),
  0 < C_L → Real.exp (Real.exp 1) ≤ T → 0 < H → H ≤ T →
  (∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → |S1 x| ≤ C_L * Real.log x / (Real.log (Real.log x)) ^ 2) →
  (|(S1 (T + H) - S1 T) / H| ≤ 2 * C_L * Real.log (2 * T) / (H * (Real.log (Real.log T)) ^ 2)) ∧
  ((2 * C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 < H) → |(S1 (T + H) - S1 T) / H| < 1)) := by
  intro S1 C_L T H hC hT hH hHT hS
  have hT_pos : 0 < T := (Real.exp_pos _).trans_le hT
  have hlogT : Real.exp 1 ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T := (Real.exp_pos _).trans_le hlogT
  have hloglogT : 1 ≤ Real.log (Real.log T) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT
  have hd : 0 < (Real.log (Real.log T)) ^ 2 :=
    pow_pos (zero_lt_one.trans_le hloglogT) _
  have endpoint (x : ℝ) (hTx : T ≤ x) (hx : x ≤ 2 * T) :
      |S1 x| ≤ C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 := by
    have hx_pos := hT_pos.trans_le hTx
    have hlogTx := Real.log_le_log hT_pos hTx
    have hlogx := Real.log_le_log hx_pos hx
    have hloglogTx := Real.log_le_log hlogT_pos hlogTx
    have hd_le := pow_le_pow_left₀ (zero_le_one.trans hloglogT) hloglogTx 2
    calc
      |S1 x| ≤ C_L * Real.log x / (Real.log (Real.log x)) ^ 2 :=
        hS x (hT.trans hTx)
      _ ≤ C_L * Real.log x / (Real.log (Real.log T)) ^ 2 :=
        div_le_div_of_nonneg_left
          (mul_nonneg hC.le (hlogT_pos.le.trans hlogTx)) hd hd_le
      _ ≤ C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogx hC.le) hd.le
  have hdiff : |S1 (T + H) - S1 T| ≤
      2 * C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 := by
    have hwindow : T + H ≤ 2 * T := by
      rw [two_mul]
      exact add_le_add_right hHT T
    have hT_upper : T ≤ 2 * T := (le_add_of_nonneg_right hH.le).trans hwindow
    calc
      |S1 (T + H) - S1 T| ≤ |S1 (T + H)| + |S1 T| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (S1 (T + H)) (-S1 T)
      _ ≤ _ := by
        rw [two_mul C_L, add_mul, add_div]
        exact add_le_add (endpoint _ (le_add_of_nonneg_right hH.le) hwindow)
          (endpoint _ le_rfl hT_upper)
  have havg : |(S1 (T + H) - S1 T) / H| ≤
      (2 * C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2) / H := by
    rw [abs_div, abs_of_pos hH]
    exact div_le_div_of_nonneg_right hdiff hH.le
  refine ⟨?_, fun h => havg.trans_lt ((div_lt_one hH).2 h)⟩
  rw [mul_comm H, ← div_div]
  exact havg
