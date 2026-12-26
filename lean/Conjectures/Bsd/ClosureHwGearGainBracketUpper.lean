import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyGain
import Conjectures.Bsd.ClosureHwClutchScalarKmono

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Assembly
open Real Filter
open scoped Topology

namespace GearBracketUpper

private theorem swap_coords (a k : ℝ) :
    ∃ z, exp z = exp a + k ^ 2 ∧
      (SPD.hv a 0 k).pull SPD.swapXY = SPD.hv (a - z) z (k * exp (-z)) := by
  let t := (SPD.hv a 0 k).pull SPD.swapXY
  have ez : exp t.logV = exp a + k ^ 2 := by
    simp [t, SPD.exp_logV, SPD.mat_swap, SPD.mat_hv]
  have eh : t.logH = a - t.logV := by
    simp [t, SPD.logH, SPD.logdet_swap, SPD.logdet_hv]
  have ek : t.theta = k * exp (-t.logV) := by
    simp [t, SPD.theta, exp_neg, SPD.exp_logV, SPD.mat_swap, SPD.mat_hv, div_eq_mul_inv]
  refine ⟨t.logV, ez, ?_⟩
  rw [← eh, ← ek, t.hv_coords]

private theorem swapped_bound (a v k : ℝ) (ha : 0 < a) :
    (SPD.hv a 0 k).dsq (SPD.hv 0 v 0) - (SPD.hv a 0 k).dsq (SPD.hv a v 0) -
      (0 - a) ^ 2 ≤ 2 * a * (exp (-a) * k ^ 2) +
        2 * (exp (-3 * a / 2 - v / 2) * k ^ 2) := by
  obtain ⟨z, ez, et⟩ := swap_coords a k
  have haz : a ≤ z := exp_le_exp.mp (by rw [ez]; exact le_add_of_nonneg_right (sq_nonneg k))
  have gap : z - a ≤ exp (-a) * k ^ 2 := by
    have h := add_one_le_exp (z - a)
    rw [exp_sub, ez, add_div, div_self (exp_pos a).ne'] at h
    rw [exp_neg, mul_comm, ← div_eq_mul_inv]
    linarith only [h]
  have shearBound :
      exp ((z - (a - z) + 0 - v) / 2) * (0 - k * exp (-z)) ^ 2 ≤
        exp (-3 * a / 2 - v / 2) * k ^ 2 := by
    calc
      _ = exp (-z - a / 2 - v / 2) * k ^ 2 := by
        rw [show -z - a / 2 - v / 2 = (z - (a - z) + 0 - v) / 2 + -z + -z by ring,
          exp_add, exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [haz]))
        (sq_nonneg k)
  have hi := SPD.dsq_hv_le (a - z) z v 0 (k * exp (-z)) 0
  have lo := SPD.coord_le_dsq_hv (a - z) z v a (k * exp (-z)) 0
  rw [← SPD.dsq_pull _ (SPD.hv 0 v 0) SPD.swapXY,
      ← SPD.dsq_pull _ (SPD.hv a v 0) SPD.swapXY, et,
      SPD.swap_hv_zero, SPD.swap_hv_zero]
  linear_combination hi + lo + 2 * shearBound + (2 * a) * gap

open OAI.NumberTheory.RankCircuits.Assembly.Param

private theorem gain_bounds {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (v k : ℝ) :
    gain r m v k ≤ m * exp ((v - (r / m)) / 2) * k ^ 2 ∧
    gain r m v k ≤ (r * exp (-(r / m)) + m * exp (-3 * (r / m) / 2 - v / 2)) * k ^ 2 := by
  unfold gain
  rw [dsq_theta _ (x r m v) (y v) rfl]
  simp only [dsq, shear, x, y, row, zero_add]
  constructor
  · have hi := SPD.dsq_hv_le (r / m) 0 0 v k 0
    have lo := SPD.coord_le_dsq_hv (r / m) 0 (r / m) v k 0
    rw [show (0 - r / m + v - 0) / 2 = (v - r / m) / 2 by ring] at hi
    linear_combination (m / 2) * hi + (m / 2) * lo
  · have h := swapped_bound (r / m) v k (div_pos hr hm)
    have er : m * (r / m) = r := by field_simp
    linear_combination (m / 2) * h + (exp (-(r / m)) * k ^ 2) * er

private theorem charge_bounds {r : ℝ} (G : Gear r) (hr : 0 < r) :
    2 * r ≤ G.charge ∧ G.charge ≤ 15 * r := by
  have hm : 0 < G.m := lt_of_lt_of_le zero_lt_one G.hm
  have cancel : G.m * (2 / G.m) = 2 := by field_simp
  have low : 2 ≤ G.m * (exp (2 / G.m) - 1) := by
    linear_combination G.m * (add_one_le_exp (2 / G.m)) - cancel
  have cap : exp (2 / G.m) ≤ 15 / 2 := by
    calc
      _ ≤ exp (1 + 1) := exp_le_exp.mpr ((div_le_iff₀ hm).mpr (by linarith [G.hm]))
      _ = exp 1 * exp 1 := exp_add _ _
      _ ≤ 15 / 2 := by nlinarith only [exp_one_lt_d9, exp_pos 1]
  have aux := add_one_le_exp (-(2 / G.m))
  rw [exp_neg] at aux
  have prod := mul_le_mul_of_nonneg_right aux (exp_pos (2 / G.m)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at prod
  have high : G.m * (exp (2 / G.m) - 1) ≤ 15 := by
    linear_combination G.m * prod + exp (2 / G.m) * cancel + 2 * cap
  unfold Gear.charge
  constructor
  · linear_combination r * low
  · linear_combination r * high

end GearBracketUpper

open GearBracketUpper

theorem Conjectures.Bsd.ClosureHwGearGainBracketUpper : ((∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → ∀ k : ℝ, OAI.NumberTheory.RankCircuits.Assembly.Param.gain r G.m G.v k ≤ G.m * Real.exp ((G.v - (r / G.m)) / 2) * k ^ 2 ∧ OAI.NumberTheory.RankCircuits.Assembly.Param.gain r G.m G.v k ≤ (r * Real.exp (-(r / G.m)) + G.m * Real.exp (-3 * (r / G.m) / 2 - G.v / 2)) * k ^ 2) ∧ (∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r), 0 < r → G.g ≤ G.m * Real.exp ((G.v - (r / G.m)) / 2) ∧ G.g ≤ r * Real.exp (-(r / G.m)) + G.m * Real.exp (-3 * (r / G.m) / 2 - G.v / 2) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 ≤ 250000 * G.charge → G.g ^ 2 / 500000 ≤ G.charge / 2))) := by
  constructor
  · intro r G hr k
    exact gain_bounds hr (lt_of_lt_of_le zero_lt_one G.hm) G.v k
  intro r G hr
  have hm : 0 < G.m := lt_of_lt_of_le zero_lt_one G.hm
  have pos : ∀ᶠ k : ℝ in 𝓝[>] (0 : ℝ), 0 < k := eventually_mem_nhdsWithin
  obtain ⟨k, hk, hb⟩ := (pos.and (G.bracket.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨h₁, h₂⟩ := gain_bounds hr hm G.v k
  have b₁ := le_of_mul_le_mul_right (hb.trans h₁) (pow_pos hk 2)
  have b₂ := le_of_mul_le_mul_right (hb.trans h₂) (pow_pos hk 2)
  have bound : G.g ≤ (r + G.m) * exp (-(r / G.m)) := by
    rw [add_mul]
    rcases le_total G.v (-(r / G.m)) with hv | hv
    · apply b₁.trans
      exact le_add_of_nonneg_of_le (mul_nonneg hr.le (exp_pos _).le)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hv])) hm.le)
    · exact b₂.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hv])) hm.le))
  obtain ⟨cl, cu⟩ := charge_bounds G hr
  refine ⟨b₁, b₂, bound, cl, cu, ?_⟩
  intro h
  have hsq := (pow_le_pow_left₀ G.hg.le bound 2).trans h
  linarith only [hsq]
