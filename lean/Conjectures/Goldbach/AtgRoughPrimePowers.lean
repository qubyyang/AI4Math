import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter Finset Real Chebyshev

theorem Conjectures.Goldbach.AtgRoughPrimePowers : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let pp (n : ℕ) := ∑ x ∈ (R n).filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  exact Ev fun n => pp n ≤ 2 * Real.sqrt n) := by
  classical
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have hbound : ∀ᶠ x : ℝ in atTop, psi x - theta x ≤ 2 * √x := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hlog] with x hx hsmall
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hl : log x ≤ 1 / 4 * x ^ (1 / 6 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
        abs_of_nonneg (rpow_nonneg hx0.le (1 / 6 : ℝ))] using hsmall
    let N := ⌊log x / log 2⌋₊
    have hN : 2 ≤ N := by
      apply Nat.le_floor
      rw [le_div_iff₀ h2, Nat.cast_ofNat, ← h4]
      exact Real.log_le_log (by norm_num) hx
    have hc : ((Ioc 2 N).card : ℝ) ≤ log x / log 2 := by
      rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le N 2)).trans
        (Nat.floor_le (div_nonneg (log_nonneg hx1) h2.le))
    have htail : (∑ k ∈ Ioc 2 N, theta (x ^ (1 / (k : ℝ)))) ≤ 1 / 2 * √x := by
      calc
        _ ≤ ∑ _k ∈ Ioc 2 N, log 4 * x ^ (1 / 3 : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hk3 : (3 : ℝ) ≤ k := by
            exact_mod_cast (show 3 ≤ k from (mem_Ioc.mp hk).1)
          refine (theta_le_log4_mul_x (rpow_nonneg hx0.le _)).trans ?_
          exact mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_exponent_le hx1 (one_div_le_one_div_of_le (by norm_num) hk3))
            (log_nonneg (by norm_num))
        _ = ((Ioc 2 N).card : ℝ) * (log 4 * x ^ (1 / 3 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (log x / log 2) * (log 4 * x ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 2 * log x * x ^ (1 / 3 : ℝ) := by
          rw [h4]
          field_simp
        _ ≤ 2 * (1 / 4 * x ^ (1 / 6 : ℝ)) * x ^ (1 / 3 : ℝ) := by
          gcongr
        _ = 1 / 2 * √x := by
          rw [sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 6 + 1 / 3 by norm_num,
            Real.rpow_add hx0]
          ring
    rw [psi_eq_theta_add_sum_theta (show 2 ≤ x by linarith), add_sub_cancel_left,
      ← add_sum_Ioc_eq_sum_Icc hN, Nat.cast_ofNat, ← sqrt_eq_rpow]
    have hs : theta (√x) ≤ 3 / 2 * √x :=
      (theta_le_log4_mul_x (sqrt_nonneg x)).trans
        (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (sqrt_nonneg x))
    linarith only [hs, htail]
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hbound)
  refine ⟨max 40003 M, le_max_left _ _, ?_⟩
  intro n hn _
  refine le_trans ?_ (hM n (le_trans (le_max_right _ _) hn))
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro p hp
  simp only [mem_filter, mem_range] at hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp.2⟩
