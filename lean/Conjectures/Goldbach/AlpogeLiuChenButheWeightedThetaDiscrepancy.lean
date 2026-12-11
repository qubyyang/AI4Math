import Main
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi

open Set Filter MeasureTheory Finset ArithmeticFunction
open scoped Interval Topology

noncomputable section
namespace ButheWeightedTheta

private lemma rh_to_halfPlane (hRH : RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hre hs1 hz
  have hnottriv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre' : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have heq := hRH s hz hnottriv hs1
  linarith

private lemma psi_error_25 (hRH : RiemannHypothesis) {x : ℝ} (hx : (73.2 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * Real.log x ^ 2 / 25 := by
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi (rh_to_halfPlane hRH) x hx
  have hrng : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  have hpsi_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x := by
    rw [hrng]; rfl
  rw [hpsi_eq] at hsch
  have h8pi : (25 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d4]
  have hnum_nn : 0 ≤ Real.sqrt x * Real.log x ^ 2 := by positivity
  exact hsch.trans (div_le_div_of_nonneg_left hnum_nn (by norm_num) h8pi)

private def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmRec n) (n + 1)

private lemma lcmRec_eq_lcmUpto : ∀ n : ℕ, lcmRec n = Nat.lcmUpto n
  | 0 => by simp [lcmRec, Nat.lcmUpto]
  | n + 1 => by
      rw [lcmRec, lcmRec_eq_lcmUpto n, Nat.lcmUpto, Nat.lcmUpto]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.lcm_insert, id_eq, Nat.lcm_comm]
      rfl

private lemma lcmRec_le_three_pow :
    ∀ n ∈ Finset.range 74, lcmRec n ≤ 3 ^ n := by
  decide

private lemma log_sq_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (22 / 10 : ℝ) * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  set y : ℝ := x ^ ((1 : ℝ) / 4)
  have hypos : 0 < y := Real.rpow_pos_of_pos hxpos _
  have hlog_y : Real.log y = Real.log x / 4 := by
    rw [Real.log_rpow hxpos]
    ring
  have hineq := Real.log_le_sub_one_of_pos (div_pos hypos (Real.exp_pos 1))
  rw [Real.log_div hypos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hineq
  have hlog_le : Real.log x ≤ (4 / Real.exp 1) * y := by
    have h1 : Real.log x / 4 ≤ y / Real.exp 1 := by linarith
    have h2 : Real.log x ≤ 4 * (y / Real.exp 1) := by linarith
    linarith [show (4 / Real.exp 1) * y = 4 * (y / Real.exp 1) by ring]
  have hsq : Real.log x ^ 2 ≤ ((4 / Real.exp 1) * y) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  have hy2 : y ^ 2 = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have hcoeff : (4 / Real.exp 1) ^ 2 ≤ (22 / 10 : ℝ) := by
    have he : (2718 : ℝ) / 1000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hd : 4 / Real.exp 1 ≤ 4 / ((2718 : ℝ) / 1000) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) he
    have hdp : (4 / Real.exp 1) ^ 2 ≤ (4 / ((2718 : ℝ) / 1000)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    linarith [show (4 / ((2718 : ℝ) / 1000)) ^ 2 ≤ (22 / 10 : ℝ) by norm_num]
  calc Real.log x ^ 2 ≤ ((4 / Real.exp 1) * y) ^ 2 := hsq
    _ = (4 / Real.exp 1) ^ 2 * Real.sqrt x := by rw [mul_pow, hy2]
    _ ≤ (22 / 10 : ℝ) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg x)

private lemma psi_le_11_div_10 (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (11 / 10 : ℝ) * x := by
  by_cases h74 : x < 74
  · have hfl_lt : ⌊x⌋₊ < 74 := (Nat.floor_lt hx).mpr h74
    have hlcm : Nat.lcmUpto ⌊x⌋₊ ≤ 3 ^ ⌊x⌋₊ := by
      rw [← lcmRec_eq_lcmUpto]
      exact lcmRec_le_three_pow ⌊x⌋₊ (Finset.mem_range.mpr hfl_lt)
    have hlog3 : Real.log 3 ≤ (11 / 10 : ℝ) := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
      have hnum : (3 : ℝ) ≤ ∑ i ∈ Finset.range 6, ((11 / 10 : ℝ) ^ i / (i.factorial : ℝ)) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      linarith
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
    have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto ⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.lcmUpto_pos ⌊x⌋₊
    have hle1 : Real.log (Nat.lcmUpto ⌊x⌋₊ : ℝ) ≤ Real.log ((3 : ℝ) ^ ⌊x⌋₊) :=
      Real.log_le_log hlcm_pos (by exact_mod_cast hlcm)
    rw [Real.log_pow] at hle1
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    nlinarith
  · have hx74 : (74 : ℝ) ≤ x := not_lt.mp h74
    have herr := (abs_le.mp (psi_error_25 hRH (x := x) (by linarith))).2
    have hlogsq := log_sq_le_sqrt (by linarith : (1 : ℝ) ≤ x)
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hbound : Real.sqrt x * Real.log x ^ 2 / 25 ≤ (1 / 10 : ℝ) * x := by
      have h1 : Real.sqrt x * Real.log x ^ 2 ≤ Real.sqrt x * ((22 / 10 : ℝ) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg x)
      have h2 : Real.sqrt x * ((22 / 10 : ℝ) * Real.sqrt x) = (22 / 10 : ℝ) * x := by
        nlinarith
      linarith
    linarith

private lemma psi_sub_theta_le_tight (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤
      (11 / 10 : ℝ) * (x ^ (2 : ℝ)⁻¹ + x ^ (3 : ℝ)⁻¹ + x ^ (5 : ℝ)⁻¹) := by
  have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := psi_le_11_div_10 hRH (Real.rpow_nonneg hx (2 : ℝ)⁻¹)
  have h3 := psi_le_11_div_10 hRH (Real.rpow_nonneg hx (3 : ℝ)⁻¹)
  have h5 := psi_le_11_div_10 hRH (Real.rpow_nonneg hx (5 : ℝ)⁻¹)
  linarith

-- A first integral of the error in the Mangoldt sum.

private def P (x : ℝ) := 2 + ∫ t in (2 : ℝ)..x, t - Chebyshev.psi t

private lemma int_deficit (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t - Chebyshev.psi t) volume a b :=
  (continuous_id.intervalIntegrable a b).sub Chebyshev.psi_mono.intervalIntegrable

private lemma P_eq {x : ℝ} (hx : 2 ≤ x) :
    P x = x ^ 2 / 2 -
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n := by
  have hsum (t : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldt n) = Chebyshev.psi t := by
    rw [Chebyshev.psi_eq_sum_Icc,
      show Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) by ext n; simp; omega,
      Finset.sum_insert (by simp)]
  have hdiff (t : ℝ) : DifferentiableAt ℝ (fun u : ℝ => u) t := differentiableAt_id
  have hint : IntegrableOn (deriv (fun u : ℝ => u)) (Icc 2 x) := by
    simp [integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (1 : ℝ))]
  have h := sum_mul_eq_sub_integral_mul₁ (f := fun u : ℝ => u)
    (c := vonMangoldt) (by simp) (by simp) x (fun t _ => hdiff t) hint
  simp only [deriv_id'', one_mul, hsum] at h
  have h' : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) * vonMangoldt n) =
      x * Chebyshev.psi x - ∫ t in (2 : ℝ)..x, Chebyshev.psi t := by
    rw [intervalIntegral.integral_of_le hx]
    rw [show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) by ext n; simp; omega,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add] at h
    exact h
  unfold P
  change 2 + (∫ t in (2 : ℝ)..x, id t - Chebyshev.psi t) = _
  rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
    Chebyshev.psi_mono.intervalIntegrable]
  simp only [id_eq, integral_id]
  simp_rw [sub_mul]
  have hsum' : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n) = Chebyshev.psi x := by
    rw [← hsum x,
      show Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) by ext n; simp; omega,
      Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum', h']
  ring

open Complex SchoenfeldRH in
private lemma P_bound (rh : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    |P x| ≤ (1 / 20 : ℝ) * (x * Real.sqrt x) + 4 * x := by
  let E := XiZetaOrder.zeroEquiv riemannXi
      (fun s h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) riemannXi_zero_re_mem
  let f (z : {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0}) :=
    (analyticOrderNatAt riemannZeta z.val : ℂ) * (x : ℂ) ^ (z.val + 1) / (z.val * (z.val + 1))
  let g (z : {z : ℂ // riemannXi z = 0}) :=
    (x * Real.sqrt x) * ((analyticOrderNatAt riemannXi z.val : ℝ) / ‖z.val‖ ^ 2)
  obtain ⟨hf, herr⟩ := GoldbachRealPsi.first_premise x hx
  have hg : Summable g := (summable_zero_inv_norm_sq rh).mul_left _
  have hdom (z : {z : ℂ // riemannXi z = 0}) : ‖f (E z)‖ ≤ g z := by
    have hre := riemannXi_zero_re_of_RH rh z.property
    have hord := XiZetaOrder.order_eq riemannXi
      (fun s h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      differentiable_riemannXi z.val (riemannXi_zero_re_mem z.property)
    have hz : ‖z.val‖ ≤ ‖z.val + 1‖ := by
      have hh : ‖z.val‖ ^ 2 ≤ ‖z.val + 1‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, add_zero, hre]
        ring_nf
        linarith
      nlinarith [norm_nonneg z.val, norm_nonneg (z.val + 1)]
    have hrpow : x ^ (z.val + 1).re = x * Real.sqrt x := by
      rw [Complex.add_re, Complex.one_re, hre, add_comm, Real.rpow_add (by linarith : 0 < x),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    change ‖(analyticOrderNatAt riemannZeta z.val : ℂ) * (x : ℂ) ^ (z.val + 1) /
      (z.val * (z.val + 1))‖ ≤ _
    rw [hord, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), hrpow]
    unfold g
    rw [← mul_div_assoc, mul_comm ((analyticOrderNatAt riemannXi z.val : ℕ) : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos (norm_pos_iff.mpr (riemannXi_zero_ne_zero z.property)))
      (by rw [pow_two]; gcongr)
  have hn : Summable (fun z => ‖f (E z)‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hdom hg
  have hfbound : ‖∑' z, f z‖ ≤ (1 / 20 : ℝ) * (x * Real.sqrt x) := by
    rw [← E.tsum_eq f]
    calc
      ‖∑' z, f (E z)‖ ≤ ∑' z, ‖f (E z)‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' z, g z := hn.tsum_le_tsum hdom hg
      _ ≤ _ := by
        unfold g
        rw [tsum_mul_left, mul_comm (1 / 20 : ℝ)]
        exact mul_le_mul_of_nonneg_left (tsum_zero_inv_norm_sq_le rh) (by positivity)
  have hmain : |x ^ 2 / 2 - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n| ≤
      (1 / 20 : ℝ) * (x * Real.sqrt x) + 4 * x := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    let X : ℂ := ((x ^ 2 / 2 : ℝ) : ℂ)
    let S : ℂ := ∑' z, f z
    let T : ℂ := ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n : ℝ) : ℂ)
    change ‖X - T‖ ≤ _
    rw [show X - T = S - (T - (X - S)) by ring]
    exact (norm_sub_le _ _).trans (add_le_add hfbound herr)
  rwa [P_eq hx]

private lemma P_continuous : Continuous P :=
  continuous_const.add (intervalIntegral.continuous_primitive int_deficit 2)

private lemma P_hasDeriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt P (t - Chebyshev.psi t) (Ioi t) t := by
  have hfloor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have Heq : Chebyshev.psi =ᶠ[𝓝[>] t] fun _ => Chebyshev.psi t := by
    filter_upwards [Ioo_mem_nhdsGT hfloor] with s hs
    have h₁ : ⌊t⌋₊ ≤ ⌊s⌋₊ := Nat.floor_mono hs.1.le
    have h₂ : ⌊s⌋₊ < ⌊t⌋₊ + 1 := (Nat.floor_lt (ht.trans hs.1.le)).mpr (by
      exact_mod_cast hs.2)
    rw [Chebyshev.psi_eq_psi_coe_floor s, Chebyshev.psi_eq_psi_coe_floor t,
      show ⌊s⌋₊ = ⌊t⌋₊ by omega]
  have hψ : ContinuousWithinAt Chebyshev.psi (Ioi t) t := by
    exact continuousWithinAt_const.congr_of_eventuallyEq Heq rfl
  have hm := (continuous_id.measurable.sub Chebyshev.psi_mono.measurable)
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
    (int_deficit 2 t) hm.aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_id.continuousWithinAt.sub hψ)).const_add _).mono Ioi_subset_Ici_self

private def w (t : ℝ) := 1 / (t * Real.log t ^ 2)
private def v (t : ℝ) := (1 + 2 / Real.log t) / (t ^ 2 * Real.log t ^ 2)
private def K (t : ℝ) := Real.sqrt t * w t
private def G (t : ℝ) := (3.6 + 18 / Real.log t) * (Real.sqrt t / Real.log t ^ 2)
private def J (t : ℝ) := -4 / Real.log t - 4 / Real.log t ^ 2

private lemma log_hd {t : ℝ} (ht : 1 < t) :
    HasDerivAt Real.log t⁻¹ t :=
  Real.hasDerivAt_log (by linarith)

private lemma w_hd {t : ℝ} (ht : 1 < t) : HasDerivAt w (-v t) t := by
  have hw := (hasDerivAt_const t (1 : ℝ)).div
    ((hasDerivAt_id t).mul ((log_hd ht).pow 2))
    (show id t * Real.log t ^ 2 ≠ 0 from mul_ne_zero (by change t ≠ 0; linarith)
      (pow_ne_zero _ (Real.log_pos ht).ne'))
  convert hw using 1
  · rfl
  unfold v
  simp only [id_eq, Pi.mul_apply, Pi.pow_apply]
  field_simp [(Real.log_pos ht).ne', show t ≠ 0 by linarith]
  ring

private lemma J_hd {t : ℝ} (ht : 1 < t) : HasDerivAt J (4 * t * v t) t := by
  have hl := (Real.log_pos ht).ne'
  have h := ((hasDerivAt_const t (-4 : ℝ)).div (log_hd ht) hl).sub
    ((hasDerivAt_const t (4 : ℝ)).div ((log_hd ht).pow 2) (pow_ne_zero _ hl))
  convert h using 1
  · rfl
  unfold v
  simp only [Pi.pow_apply]
  field_simp [hl, show t ≠ 0 by linarith]
  ring

private lemma G_hd {t : ℝ} (ht : 1 < t) :
    HasDerivAt G ((1.8 + 1.8 / Real.log t - 54 / Real.log t ^ 2) * K t) t := by
  have hl := (Real.log_pos ht).ne'
  have hs := Real.sqrt_pos.2 (show 0 < t by linarith)
  have h := ((hasDerivAt_const t (3.6 : ℝ)).add
    ((hasDerivAt_const t (18 : ℝ)).div (log_hd ht) hl)).mul
    ((Real.hasDerivAt_sqrt (by linarith : t ≠ 0)).div
      ((log_hd ht).pow 2) (pow_ne_zero _ hl))
  convert h using 1
  · rfl
  unfold K w
  simp only [Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  have hs' : 1 / (2 * Real.sqrt t) = Real.sqrt t / (2 * t) := by
    field_simp [hs.ne', show t ≠ 0 by linarith]
    nlinarith [Real.sq_sqrt (show 0 ≤ t by linarith)]
  rw [hs']
  field_simp [hl, show t ≠ 0 by linarith]
  ring

private lemma P_compose {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t - Chebyshev.psi t) * w t) =
      P b * w b - P a * w a + ∫ t in a..b, P t * v t := by
  have ht (t : ℝ) (h : t ∈ [[a,b]]) : 1 < t := by
    rw [uIcc_of_le hab] at h
    exact ha.trans_le h.1
  have hw : ContinuousOn w [[a,b]] := fun t h => (w_hd (ht t h)).continuousAt.continuousWithinAt
  have hv : ContinuousOn v [[a,b]] := by
    intro t h
    have h1 := ht t h
    have h0 : t ≠ 0 := by linarith
    have hl := (Real.log_pos h1).ne'
    unfold v
    exact ((continuousAt_const.add (continuousAt_const.div (Real.continuousAt_log h0) hl)).div
      ((continuousAt_id.pow 2).mul ((Real.continuousAt_log h0).pow 2))
      (show t ^ 2 * Real.log t ^ 2 ≠ 0 from mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hl))).continuousWithinAt
  have he := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    P_continuous.continuousOn hw
    (fun t h => P_hasDeriv (by rw [min_eq_left hab] at h; linarith [h.1]))
    (fun t h => (w_hd (by rw [min_eq_left hab] at h; linarith [h.1])).hasDerivWithinAt)
    (int_deficit a b) (hv.neg.intervalIntegrable)
  change (∫ t in a..b, (t - Chebyshev.psi t) * w t + P t * (-v) t) = _ at he
  rw [intervalIntegral.integral_add ((int_deficit a b).mul_continuousOn hw)
    (hv.neg.intervalIntegrable.continuousOn_mul P_continuous.continuousOn)] at he
  change (∫ t in a..b, (t - Chebyshev.psi t) * w t) + (∫ t in a..b, P t * -v t) = _ at he
  simp_rw [mul_neg, intervalIntegral.integral_neg] at he
  linarith

private lemma root_ratio {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : p ≤ 1 / 2)
    {a c : ℝ} (ha : 0 < a) (hat : a ≤ t) (hc : 0 < c)
    (h : 1 ≤ c * a ^ (1 / 2 - p)) : t ^ p ≤ c * Real.sqrt t := by
  rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = p + (1 / 2 - p) by ring, Real.rpow_add ht]
  have hh : 1 ≤ c * t ^ (1 / 2 - p) := h.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hat (sub_nonneg.mpr hp)) hc.le)
  nlinarith [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht.le p)]

private lemma root_cert {a c p : ℝ} {n : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hn : 0 < n) (h : 1 ≤ c ^ n * a ^ (p * (n : ℝ))) : 1 ≤ c * a ^ p := by
  by_contra! hh
  have hh' := pow_lt_pow_left₀ hh (by positivity) hn.ne'
  rw [mul_pow, one_pow, show (a ^ p) ^ n = a ^ (p * (n : ℝ)) by
    rw [Real.rpow_mul ha.le, Real.rpow_natCast] ] at hh'
  exact (not_lt_of_ge h) hh'

private lemma scaled_pp (rh : RiemannHypothesis) {t a c d : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (hc : 0 < c) (hd : 0 < d)
    (h₁ : 1 ≤ c * a ^ (1 / 6 : ℝ)) (h₂ : 1 ≤ d * a ^ (3 / 10 : ℝ)) :
    Chebyshev.psi t - Chebyshev.theta t ≤ (11/10 : ℝ) * (1+c+d) * Real.sqrt t := by
  have ht := ha.trans_le hat
  have h₁' := root_ratio ht (show (3 : ℝ)⁻¹ ≤ 1 / 2 by norm_num) ha hat hc (by
    convert h₁ using 3; norm_num)
  have h₂' := root_ratio ht (show (5 : ℝ)⁻¹ ≤ 1 / 2 by norm_num) ha hat hd (by
    convert h₂ using 3; norm_num)
  have h := psi_sub_theta_le_tight rh ht.le
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') (show (0:ℝ) ≤ 11/10 by norm_num)]

private lemma log_1500 : 7.31 < Real.log 1500 ∧ Real.log 1500 < 7.314 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    rw [show (7.31 : ℝ) = ((10 : ℕ) : ℝ) * (0.731 : ℝ) by norm_num, Real.exp_nat_mul]
    have h := Real.exp_bound' (x := (0.731 : ℝ)) (by norm_num) (by norm_num) (n := 9) (by decide)
    have he : Real.exp 0.731 ≤ 2.07717 := h.trans (by
      norm_num [Finset.sum_range_succ, Nat.factorial])
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_nonneg _) he 10) (by norm_num)
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (7.314 : ℝ)) (by norm_num) 23
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial]) h

private lemma scalar_w_pos {t : ℝ} (ht : 1 < t) : 0 < w t := by
  unfold w
  have := Real.log_pos ht
  have : 0 < t := by linarith
  positivity

private lemma scalar_v_pos {t : ℝ} (ht : 1 < t) : 0 < v t := by
  have := Real.log_pos ht
  unfold v
  have : 0 < t := by linarith
  positivity

private lemma smooth_v {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn v [[a,b]] := by
  rw [uIcc_of_le hab]
  intro t ht
  have hpos := ha.trans_le ht.1
  have h0 : 0 < t := by linarith
  have hl := Real.log_pos hpos
  unfold v
  exact ((continuousAt_const.add (continuousAt_const.div (Real.continuousAt_log h0.ne') hl.ne')).div
    ((continuousAt_id.pow 2).mul ((Real.continuousAt_log h0.ne').pow 2))
    (show t ^ 2 * Real.log t ^ 2 ≠ 0 from mul_ne_zero (pow_ne_zero _ h0.ne')
      (pow_ne_zero _ hl.ne'))).continuousWithinAt

private lemma smooth_K {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn K [[a,b]] := by
  rw [uIcc_of_le hab]
  intro t ht
  exact (Real.continuous_sqrt.continuousAt.mul (w_hd (ha.trans_le ht.1)).continuousAt).continuousWithinAt

private def B (t : ℝ) := (Chebyshev.psi t - Chebyshev.theta t) * w t +
  (1 / 20 : ℝ) * (t * Real.sqrt t) * v t

private lemma B_cont_bound {t : ℝ} (ht : 1 < t) {c : ℝ}
    (hc : Chebyshev.psi t - Chebyshev.theta t + (1 / 20 : ℝ) *
        (1 + 2 / Real.log t) * Real.sqrt t ≤ c * Real.sqrt t) :
    B t ≤ c * K t := by
  have h0 : 0 < t := by linarith
  have hl := Real.log_pos ht
  have hw := mul_le_mul_of_nonneg_right hc (scalar_w_pos ht).le
  convert hw using 1
  · unfold B v w
    field_simp [h0.ne', hl.ne']
  · unfold K
    ring

private lemma B_small (rh : RiemannHypothesis) {t : ℝ} (ht : 1500 ≤ t) :
    B t ≤ 1.62 * K t := by
  have hlog : 7.31 ≤ Real.log t := log_1500.1.le.trans (Real.log_le_log (by norm_num) ht)
  have hpsi := scaled_pp rh (by norm_num) ht (show 0 < (0.3 : ℝ) by norm_num)
    (show 0 < (0.112 : ℝ) by norm_num)
    (root_cert (a := 1500) (c := 0.3) (n := 6) (by norm_num) (by norm_num) (by decide) (by
      rw [show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      norm_num))
    (root_cert (n := 10) (by norm_num) (by norm_num) (by decide) (by
      rw [show (3 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num))
  apply B_cont_bound (by linarith)
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ (2 : ℝ) by norm_num)
    (show 0 < (7.31 : ℝ) by norm_num) hlog
  have hc : (11 / 10 : ℝ) * (1 + 0.3 + 0.112) +
      (1 / 20) * (1 + 2 / Real.log t) ≤ 1.62 := by linarith
  calc
    _ ≤ _ := add_le_add hpsi le_rfl
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg t)

private lemma B_large (rh : RiemannHypothesis) {t : ℝ} (ht : 32768 ≤ t) :
    B t ≤ (1.8 + 1.8 / Real.log t - 54 / Real.log t ^ 2) * K t := by
  have hlog : 10 ≤ Real.log t := by
    have hl : Real.log 32768 = 15 * Real.log 2 := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : 0 < (32768 : ℝ)) ht]
  have hpsi := scaled_pp rh (by norm_num) ht (show 0 < (0.18 : ℝ) by norm_num)
    (show 0 < (0.05 : ℝ) by norm_num)
    (root_cert (a := 32768) (c := 0.18) (n := 6) (by norm_num) (by norm_num) (by decide) (by
      rw [show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      norm_num))
    (root_cert (n := 10) (by norm_num) (by norm_num) (by decide) (by
      rw [show (3 / 10 : ℝ) * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num))
  have hh : B t ≤ 1.44 * K t := by
    apply B_cont_bound (by linarith)
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ (2 : ℝ) by norm_num)
      (show 0 < (10 : ℝ) by norm_num) hlog
    have hc : (11 / 10 : ℝ) * (1 + 0.18 + 0.05) +
        (1 / 20) * (1 + 2 / Real.log t) ≤ 1.44 := by linarith
    calc
      _ ≤ _ := add_le_add hpsi le_rfl
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg t)
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg t)
    (scalar_w_pos (by linarith)).le))
  have hp : 0 < Real.log t := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ Real.log t by linarith)]

private lemma B_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable B volume a b := by
  have hw : ContinuousOn w [[a,b]] := by
    rw [uIcc_of_le hab]
    exact fun t ht => (w_hd (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  exact (((Chebyshev.psi_mono.intervalIntegrable (a := a) (b := b)).sub
    (Chebyshev.theta_mono.intervalIntegrable (a := a) (b := b))).mul_continuousOn hw).add
    ((continuous_const.mul (continuous_id.mul Real.continuous_sqrt)).continuousOn.mul
      (smooth_v ha hab) |>.intervalIntegrable)

private lemma small_piece (rh : RiemannHypothesis) {a b l : ℝ} (ha : 1500 ≤ a)
    (hab : a ≤ b) (hl : 0 < l) (hla : l ≤ Real.log a) :
    (∫ t in a..b, B t) ≤ (3.24 / l ^ 2) * (Real.sqrt b - Real.sqrt a) := by
  have ha1 : 1 < a := by linarith
  let F := fun t : ℝ => (3.24 / l ^ 2) * Real.sqrt t
  have hf (t : ℝ) (ht : t ∈ [[a,b]]) : 1 < t := by
    rw [uIcc_of_le hab] at ht
    exact ha1.trans_le ht.1
  have hd (t : ℝ) (ht : t ∈ [[a,b]]) :
      HasDerivAt F ((3.24 / l ^ 2) * (1 / (2 * Real.sqrt t))) t := by
    exact (Real.hasDerivAt_sqrt (by linarith [hf t ht])).const_mul _
  have hi : IntervalIntegrable (fun t => (3.24 / l ^ 2) * (1 / (2 * Real.sqrt t))) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact fun t ht => (continuousAt_const.mul (continuousAt_const.div
      (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (by linarith [hf t ht])).ne'))).continuousWithinAt
  have hbound : (∫ t in a..b, B t) ≤ ∫ t in a..b, (3.24 / l ^ 2) * (1 / (2 * Real.sqrt t)) := by
    apply intervalIntegral.integral_mono_on hab (B_integrable ha1 hab) hi
    intro t ht
    have ht1 : 1 < t := ha1.trans_le ht.1
    have hlt := hla.trans (Real.log_le_log (by linarith) ht.1)
    have hls := pow_le_pow_left₀ hl.le hlt 2
    have hsq := Real.mul_self_sqrt (show 0 ≤ t by linarith)
    have hs := Real.sqrt_pos.2 (show 0 < t by linarith)
    calc
      B t ≤ 1.62 * K t := B_small rh (ha.trans ht.1)
      _ = 1.62 / (Real.sqrt t * Real.log t ^ 2) := by
        unfold K w
        field_simp [(Real.log_pos ht1).ne', hs.ne', show t ≠ 0 by linarith]
        nlinarith
      _ ≤ 1.62 / (Real.sqrt t * l ^ 2) := div_le_div_of_nonneg_left (by norm_num)
        (mul_pos hs (sq_pos_of_pos hl)) (mul_le_mul_of_nonneg_left hls hs.le)
      _ = _ := by field_simp [hl.ne', hs.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hbound
  unfold F at hbound
  linarith

private lemma early_integral (rh : RiemannHypothesis) :
    (∫ t in (1500 : ℝ)..32768, B t) ≤ 6.8 := by
  have h1 := small_piece rh (a := 1500) (b := 8192) (l := 7.31)
    le_rfl (by norm_num) (by norm_num) log_1500.1.le
  have h2 := small_piece rh (a := 8192) (b := 32768) (l := 9.01)
    (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9])
  have hs (a l u : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : 0 ≤ u)
      (hlo : l ^ 2 ≤ a) (hhi : a ≤ u ^ 2) : l ≤ Real.sqrt a ∧ Real.sqrt a ≤ u := by
    rw [← Real.sq_sqrt ha] at hlo hhi
    exact ⟨(sq_le_sq₀ hl (Real.sqrt_nonneg _)).mp hlo,
      (sq_le_sq₀ (Real.sqrt_nonneg _) hu).mp hhi⟩
  have hs₁ := (hs 1500 38.7 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hs₂ := hs 8192 90.5 90.51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs₃ := (hs 32768 181 181.02 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (B_integrable (a := 1500) (b := 8192) (by norm_num) (by norm_num))
    (B_integrable (a := 8192) (b := 32768) (by norm_num) (by norm_num))]
  linarith [hs₂.1, hs₂.2]

private lemma G_32768 : 8.85 ≤ G 32768 := by
  have hl : Real.log 32768 = 15 * Real.log 2 := by
    rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h0 : 0 < Real.log 32768 := Real.log_pos (by norm_num)
  have h1 : Real.log 32768 ≤ 10.4 := by linarith [Real.log_two_lt_d9]
  have hs : (181 : ℝ) ≤ Real.sqrt 32768 := by
    rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 181) (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
    norm_num
  unfold G
  calc
    (8.85 : ℝ) ≤ (3.6 + 18 / 10.4) * (181 / 10.4 ^ 2) := by norm_num
    _ ≤ _ := by gcongr

private lemma B_total (rh : RiemannHypothesis) {x : ℝ} (hx : 32768 ≤ x) :
    (∫ t in (1500 : ℝ)..x, B t) ≤ G x - 2.05 := by
  have ht (t : ℝ) (h : t ∈ [[(32768 : ℝ), x]]) : 1 < t := by
    rw [uIcc_of_le hx] at h
    linarith [h.1]
  have hi : IntervalIntegrable (fun t => (1.8 + 1.8 / Real.log t - 54 / Real.log t ^ 2) * K t)
      volume 32768 x := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.mul ?_ (smooth_K (by norm_num) hx)
    intro t h
    have h0 : t ≠ 0 := by linarith [ht t h]
    have hl := (Real.log_pos (ht t h)).ne'
    exact ((continuousAt_const.add (continuousAt_const.div (Real.continuousAt_log h0) hl)).sub
      (continuousAt_const.div ((Real.continuousAt_log h0).pow 2) (pow_ne_zero _ hl))).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => G_hd (ht t h)) hi
  have h := intervalIntegral.integral_mono_on hx (B_integrable (by norm_num) hx) hi
    (fun t h => B_large rh h.1)
  rw [he] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (B_integrable (a := 1500) (b := 32768) (by norm_num) (by norm_num))
    (B_integrable (by norm_num) hx)]
  linarith [early_integral rh, G_32768]

private lemma exp_hasSum (u : ℝ) : HasSum (fun n : ℕ => u ^ n / n.factorial) (Real.exp u) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u

private lemma exp_tail {u : ℝ} (hu : 0 ≤ u) (hu8 : u ≤ 8) {N : ℕ} (hN : 32 ≤ N) :
    (∑' k : ℕ, u ^ (k + N) / (k + N).factorial) ≤ 2 * (8 : ℝ) ^ N / N.factorial := by
  let q : ℝ := 8 ^ N / N.factorial
  have hq : 0 ≤ q := by unfold q; positivity
  have hstep (k : ℕ) : u ^ (k+N) / ((k+N).factorial : ℝ) ≤ q * (1/2 : ℝ) ^ k := by
    induction k with
    | zero =>
        simp only [zero_add, pow_zero, mul_one, q]
        gcongr
    | succ k ih =>
        have hk : (16 : ℝ) ≤ (k + N + 1 : ℕ) := by exact_mod_cast (by omega : 16 ≤ k + N + 1)
        have hmul : u ^ (k+N) / ((k+N).factorial : ℝ) * (u / (k+N+1 : ℕ)) ≤
            (q * (1/2 : ℝ) ^ k) * (1/2 : ℝ) := by
          have hd : (0 : ℝ) < ((k+N+1 : ℕ) : ℝ) := by positivity
          have hratio : u / ((k+N+1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) :=
            (div_le_iff₀ hd).mpr (by linarith)
          exact mul_le_mul ih hratio (by positivity) (by positivity)
        rw [show k+1+N = k+N+1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        convert hmul using 1 <;>
          field_simp [show (((k + N).factorial : ℕ) : ℝ) ≠ 0 by positivity]
  have hs : Summable (fun k : ℕ => q * (1/2 : ℝ) ^ k) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left _
  have hsu : Summable (fun k : ℕ => u ^ (k+N) / ((k+N).factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hstep hs
  calc
    _ ≤ ∑' k : ℕ, q * (1/2 : ℝ)^k := hsu.tsum_le_tsum hstep hs
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; unfold q; ring

private lemma exp_poly {u : ℝ} (hu : 0 ≤ u) (hu8 : u ≤ 8) :
    Real.exp u ≤ (∑ k ∈ range 33, u ^ k / (k.factorial : ℝ)) + (1 / 10^6 : ℝ) := by
  rw [← (exp_hasSum u).tsum_eq, ← (exp_hasSum u).summable.sum_add_tsum_nat_add 33]
  linarith [(exp_tail hu hu8 (N := 33) (by decide)).trans
    (show 2 * (8 : ℝ)^33 / ((33 : ℕ).factorial : ℝ) ≤ 1 / 10^6 by norm_num [Nat.factorial])]

private def polyLi (u : ℝ) := ∑ k ∈ range 32,
  u ^ (k + 1) / (((k+1 : ℕ) : ℝ) * ((k+1).factorial : ℝ))

private def approxLi (u : ℝ) := Real.log u + polyLi u

private lemma approxLi_hd {u : ℝ} (hu : 0 < u) :
    HasDerivAt approxLi ((∑ k ∈ range 33, u ^ k / (k.factorial : ℝ)) / u) u := by
  have hpoly (k : ℕ) : HasDerivAt (fun u : ℝ =>
      u ^ (k + 1) / (((k+1 : ℕ) : ℝ) * ((k+1).factorial : ℝ)))
      (u ^ k / ((k+1).factorial : ℝ)) u := by
    convert (hasDerivAt_pow (k+1) u).div_const (((k+1 : ℕ) : ℝ) * ((k+1).factorial : ℝ)) using 1
    simp only [Nat.add_sub_cancel]
    field_simp
  have hs := HasDerivAt.fun_sum (fun k (_ : k ∈ range 32) => hpoly k)
  convert (Real.hasDerivAt_log hu.ne').add hs using 1
  · rfl
  · rw [Finset.sum_range_succ', add_div, Finset.sum_div]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_div]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    field_simp [hu.ne']

private lemma init_series_bound :
    (∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) ≤
      polyLi (Real.log 2) + (1 / 10^6 : ℝ) := by
  let u := Real.log 2
  have hu : 0 ≤ u := by unfold u; exact Real.log_nonneg (by norm_num)
  have hu8 : u ≤ 8 := by unfold u; linarith [Real.log_two_lt_d9]
  let f := fun k : ℕ => u ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  let g := fun k : ℕ => u ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hfg (k : ℕ) : f k ≤ g k := by
    unfold f g
    gcongr
    have h : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (((k+1).factorial : ℕ) : ℝ) by positivity)]
  have hg : Summable g := (summable_nat_add_iff 1).mpr (exp_hasSum u).summable
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ => by unfold f; positivity) hfg hg
  change (∑' k, f k) ≤ _
  rw [← hf.sum_add_tsum_nat_add 32]
  change polyLi u + _ ≤ polyLi u + _
  have hg' : Summable (fun k : ℕ => g (k + 32)) := (summable_nat_add_iff 32).mpr hg
  refine add_le_add le_rfl (((summable_nat_add_iff 32).mpr hf).tsum_le_tsum
    (fun k => hfg (k + 32)) hg' |>.trans ?_)
  exact (exp_tail hu hu8 (N := 33) (by decide)).trans (by norm_num [Nat.factorial])

private lemma log_log_approx : Real.log (Real.log 1500) < 1.991 := by
  apply (Real.log_lt_iff_lt_exp (Real.log_pos (by norm_num))).mpr
  refine log_1500.2.trans_le ?_
  exact (show (7.314 : ℝ) ≤ ∑ k ∈ range 10, (1.991 : ℝ) ^ k / (k.factorial : ℝ) by
    norm_num [Finset.sum_range_succ, Nat.factorial]).trans (Real.sum_le_exp_of_nonneg (by norm_num) 10)

private lemma li_1500_upper :
    Real.eulerMascheroniConstant + Real.log (Real.log 2) +
      (∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) +
      (∫ t in (2 : ℝ)..1500, 1 / Real.log t) ≤ 248.1 := by
  let F := fun t : ℝ => approxLi (Real.log t) + (1 / 10^6 : ℝ) * Real.log (Real.log t)
  let f := fun t : ℝ => ((∑ k ∈ range 33, Real.log t ^ k / (k.factorial : ℝ)) +
      (1 / 10^6 : ℝ)) / (t * Real.log t)
  have ht (t : ℝ) (h : t ∈ [[(2 : ℝ),1500]]) : 1 < t := by
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 1500)] at h
    linarith [h.1]
  have hF (t : ℝ) (h : t ∈ [[(2 : ℝ),1500]]) : HasDerivAt F (f t) t := by
    have hl := Real.log_pos (ht t h)
    have ht0 : t ≠ 0 := by linarith [ht t h]
    convert ((approxLi_hd hl).comp t (log_hd (ht t h))).add
      (((Real.hasDerivAt_log hl.ne').comp t (log_hd (ht t h))).const_mul (1 / 10^6 : ℝ)) using 1
    · rfl
    · unfold f
      field_simp [hl.ne', ht0]
  have hc : ContinuousOn f [[(2 : ℝ),1500]] := by
    intro t h
    have h0 : 0 < t := by linarith [ht t h]
    have hl := Real.log_pos (ht t h)
    have hlog := Real.continuousAt_log h0.ne'
    have hs := HasDerivAt.fun_sum (fun k (_ : k ∈ range 33) =>
      ((log_hd (ht t h)).pow k).div_const (k.factorial : ℝ))
    exact ((hs.continuousAt.add continuousAt_const).div (continuousAt_id.mul hlog)
      (mul_ne_zero h0.ne' hl.ne')).continuousWithinAt
  have hc' : ContinuousOn (fun t : ℝ => 1 / Real.log t) [[(2 : ℝ),1500]] := by
    intro t h
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith [ht t h]))
      (Real.log_pos (ht t h)).ne').continuousWithinAt
  have hI : (∫ t in (2 : ℝ)..1500, 1 / Real.log t) ≤ ∫ t in (2 : ℝ)..1500, f t :=
    intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 1500)
    hc'.intervalIntegrable hc.intervalIntegrable (fun t h => show 1 / Real.log t ≤ f t by
      have h0 : 0 < t := by linarith [h.1]
      have hl := Real.log_pos (by linarith [h.1] : 1 < t)
      have hlu : Real.log t ≤ 8 :=
        (Real.log_le_log h0 h.2).trans (by linarith [log_1500.2])
      have he := exp_poly hl.le hlu
      rw [Real.exp_log h0] at he
      unfold f
      rw [div_le_div_iff₀ hl (mul_pos h0 hl)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he hl.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable] at hI
  unfold F approxLi at hI
  have hp : polyLi (Real.log 1500) ≤ 245.406 := by
    calc
      _ ≤ polyLi 7.314 := by
        unfold polyLi
        apply Finset.sum_le_sum
        intro k _
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) log_1500.2.le _) (by positivity)
      _ ≤ _ := by norm_num [polyLi, Finset.sum_range_succ, Nat.factorial]
  have hlo : -1 ≤ Real.log (Real.log 2) := by
    rw [Real.le_log_iff_exp_le (Real.log_pos (by norm_num)), Real.exp_neg]
    calc
      (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = (1 / 2 : ℝ) := by norm_num
      _ ≤ _ := by linarith [Real.log_two_gt_d9]
  linarith [init_series_bound, Real.eulerMascheroniConstant_lt_two_thirds, log_log_approx]

private lemma theta_1500_upper : Chebyshev.theta 1500 ≤ 1462.55 := by
  rw [Chebyshev.theta_eq_log_primorial]
  have hfl : ⌊(1500 : ℝ)⌋₊ = 1500 := by norm_num
  rw [hfl]
  have hp : primorial 1500 ≤ 2 ^ 2110 := by
    change (∏ p ∈ @Finset.filter ℕ Nat.Prime Nat.decidablePrime (range 1501), p) ≤ 2 ^ 2110
    rw [Nat.decidablePrime_csimp]
    decide +kernel
  have hpos : 0 < primorial 1500 := primorial_pos _
  calc
    _ ≤ Real.log ((2 : ℝ) ^ (2110 : ℕ)) := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hp)
    _ ≤ _ := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]

private lemma pi_1500 : (Nat.primeCounting ⌊(1500 : ℝ)⌋₊ : ℝ) = 239 := by
  have hfl : ⌊(1500 : ℝ)⌋₊ = 1500 := by norm_num
  rw [hfl]
  have hp : Nat.primeCounting 1500 = 239 := by
    change @Nat.count Nat.Prime Nat.decidablePrime 1501 = 239
    rw [Nat.decidablePrime_csimp]
    decide +kernel
  exact_mod_cast hp

private lemma anchor_upper :
    Real.eulerMascheroniConstant + Real.log (Real.log 2) +
      (∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) +
      (∫ t in (2 : ℝ)..1500, 1 / Real.log t) -
      (Nat.primeCounting ⌊(1500 : ℝ)⌋₊ : ℝ) - (1500 - Chebyshev.theta 1500) / Real.log 1500 ≤ 4 := by
  rw [pi_1500]
  have hdiv : (5.1 : ℝ) ≤ (1500 - Chebyshev.theta 1500) / Real.log 1500 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
    linarith [theta_1500_upper, log_1500.2]
  linarith [li_1500_upper]

private def R (t : ℝ) := Real.sqrt t / Real.log t ^ 2

private lemma R_hd {t : ℝ} (ht : 1 < t) :
    HasDerivAt R ((1 / 2 - 2 / Real.log t) * K t) t := by
  have hl := Real.log_pos ht
  have h0 : 0 < t := by linarith
  have hs := Real.sqrt_pos.2 h0
  convert (Real.hasDerivAt_sqrt h0.ne').div ((log_hd ht).pow 2) (pow_ne_zero _ hl.ne') using 1
  · rfl
  unfold K w
  simp only [Pi.pow_apply]
  have hs' : 1 / (2 * Real.sqrt t) = Real.sqrt t / (2 * t) := by
    field_simp [hs.ne', h0.ne']
    nlinarith [Real.sq_sqrt h0.le]
  rw [hs']
  field_simp [hl.ne', h0.ne']
  ring

private lemma R_lower {x : ℝ} (hx : 10^7 ≤ x) : 11 ≤ R x := by
  let k : ℝ := 10^7
  have hk : 1 < k := by norm_num [k]
  have hlk : Real.log k = 7 * Real.log 10 := by dsimp [k]; rw [Real.log_pow]; norm_num
  have hloglo : 4 ≤ Real.log k := by
    have hh : Real.log 128 ≤ Real.log k := Real.log_le_log (by norm_num) (by norm_num [k])
    have h128 : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [h128] at hh
    linarith only [hh, Real.log_two_gt_d9]
  have hm : MonotoneOn R (Ici k) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici k)
    · exact fun t ht => (R_hd (hk.trans_le ht)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t ht => (R_hd (hk.trans ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have h1 := hk.trans ht
      rw [(R_hd h1).deriv]
      have hl := Real.log_pos h1
      have hh := hloglo.trans (Real.log_le_log (by linarith) ht.le)
      have hdiv : 2 / Real.log t ≤ 1 / 2 := (div_le_iff₀ hl).mpr (by linarith)
      exact mul_nonneg (sub_nonneg.mpr hdiv) (mul_nonneg (Real.sqrt_nonneg _) (scalar_w_pos h1).le)
  have hxk : k ≤ x := hx
  refine le_trans ?_ (hm (mem_Ici.mpr (le_refl k)) (mem_Ici.mpr hxk) hxk)
  have hloghi : Real.log k ≤ 16.3 := by
    have h10 : Real.log 10 ≤ 2.32 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      exact (show (10 : ℝ) ≤ ∑ k ∈ range 8, (2.32 : ℝ) ^ k / (k.factorial : ℝ) by
        norm_num [Finset.sum_range_succ, Nat.factorial]).trans
        (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    rw [hlk]
    exact (mul_le_mul_of_nonneg_left h10 (by norm_num : (0 : ℝ) ≤ 7)).trans (by norm_num)
  have hs : (3100 : ℝ) ≤ Real.sqrt k := by
    rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3100) (Real.sqrt_nonneg k),
      Real.sq_sqrt (by linarith)]
    norm_num [k]
  unfold R
  calc
    (11 : ℝ) ≤ 3100 / 16.3 ^ 2 := by norm_num
    _ ≤ _ := by gcongr

private lemma P_scaled (rh : RiemannHypothesis) {t : ℝ} (ht : 2 ≤ t) :
    |P t| * w t ≤ (1 / 20 : ℝ) * R t + 4 / Real.log t ^ 2 := by
  have hp := mul_le_mul_of_nonneg_right (P_bound rh ht) (scalar_w_pos (by linarith)).le
  convert hp using 1
  unfold w R
  field_simp [show t ≠ 0 by linarith, (Real.log_pos (by linarith : 1 < t)).ne']

private lemma anchor_errors :
    (1 / 20 : ℝ) * R 1500 + 4 / Real.log 1500 ^ 2 - J 1500 ≤ 0.75 := by
  have hl := log_1500.1.le
  have hs : Real.sqrt 1500 ≤ 39 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg (1500 : ℝ)) (by norm_num : (0 : ℝ) ≤ 39),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have ha : R 1500 ≤ 39 / (7.31 : ℝ)^2 := by unfold R; gcongr
  have hb : 4 / Real.log 1500 ^ 2 ≤ 4 / (7.31 : ℝ)^2 := by gcongr
  have hc : 4 / Real.log 1500 ≤ 4 / (7.31 : ℝ) := by gcongr
  calc
    _ = (1 / 20 : ℝ) * R 1500 + 2 * (4 / Real.log 1500 ^ 2) + 4 / Real.log 1500 := by
      simp only [J, neg_div]
      ring
    _ ≤ (1 / 20 : ℝ) * (39 / 7.31 ^ 2) + 2 * (4 / 7.31 ^ 2) + 4 / 7.31 := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left hb (by norm_num))) hc
    _ ≤ 0.75 := by norm_num

private lemma weighted_upper (rh : RiemannHypothesis) {x : ℝ} (hx : 10^7 ≤ x) :
    (∫ t in (1500 : ℝ)..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2)) ≤
      G x + (1 / 20 : ℝ) * R x - 1.3 := by
  have hx' : (1500 : ℝ) ≤ x := by linarith
  have hx'' : (32768 : ℝ) ≤ x := by linarith
  have ha : (1 : ℝ) < 1500 := by norm_num
  have hv := smooth_v ha hx'
  have hw : ContinuousOn w [[(1500 : ℝ), x]] := by
    rw [uIcc_of_le hx']
    exact fun t ht => (w_hd (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hPP : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * w t) volume 1500 x :=
    ((Chebyshev.psi_mono.intervalIntegrable (a := 1500) (b := x)).sub
      Chebyshev.theta_mono.intervalIntegrable).mul_continuousOn hw
  have hPv : IntervalIntegrable (fun t => P t * v t) volume 1500 x :=
    hv.intervalIntegrable.continuousOn_mul P_continuous.continuousOn
  have hJ : IntervalIntegrable (fun t => 4 * t * v t) volume 1500 x :=
    ((continuous_const.mul continuous_id).continuousOn.mul hv).intervalIntegrable
  have hcomp := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := J)
    (fun t h => J_hd (by rw [uIcc_of_le hx'] at h; linarith [h.1])) hJ
  have hcompare : (∫ t in (1500 : ℝ)..x, (Chebyshev.psi t - Chebyshev.theta t) * w t + P t * v t) ≤
      (∫ t in (1500 : ℝ)..x, B t) + J x - J 1500 := by
    have he : (∫ t in (1500 : ℝ)..x, B t) + J x - J 1500 =
        (∫ t in (1500 : ℝ)..x, B t) + (∫ t in (1500 : ℝ)..x, 4 * t * v t) := by
      rw [hcomp]
      ring
    rw [he, ← intervalIntegral.integral_add (B_integrable ha hx') hJ]
    apply intervalIntegral.integral_mono_on hx' (hPP.add hPv) ((B_integrable ha hx').add hJ)
    intro t ht
    have ht' : 1 < t := by linarith [ht.1]
    have hpb := (le_abs_self _).trans (P_bound rh (by linarith [ht.1] : 2 ≤ t))
    have hprod := mul_le_mul_of_nonneg_right hpb (scalar_v_pos ht').le
    unfold B
    linarith only [hprod]
  have hfinal :
      (∫ t in (1500 : ℝ)..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2)) =
      P x * w x - P 1500 * w 1500 +
        ∫ t in (1500 : ℝ)..x, (Chebyshev.psi t - Chebyshev.theta t) * w t + P t * v t := by
    have hsplit : (fun t : ℝ => (t - Chebyshev.theta t) / (t * Real.log t ^ 2)) =
        fun t => (t - Chebyshev.psi t) * w t + (Chebyshev.psi t - Chebyshev.theta t) * w t := by
      funext t
      unfold w
      rw [div_eq_mul_inv]
      ring
    rw [hsplit, intervalIntegral.integral_add ((int_deficit 1500 x).mul_continuousOn hw) hPP,
      intervalIntegral.integral_add hPP hPv, P_compose ha hx']
    ring
  have hx1 : 1 < x := by linarith
  have hu := mul_le_mul_of_nonneg_right (le_abs_self (P x)) (scalar_w_pos hx1).le
  have hl := mul_le_mul_of_nonneg_right (neg_le_abs (P 1500)) (scalar_w_pos ha).le
  rw [neg_mul] at hl
  rw [hfinal]
  have hJx : 4 / Real.log x ^ 2 + J x ≤ 0 := by
    have he : 4 / Real.log x ^ 2 + J x = -(4 / Real.log x) := by
      simp only [J, neg_div]
      ring
    rw [he]
    exact neg_nonpos.mpr (div_nonneg (by norm_num) (Real.log_pos hx1).le)
  linarith only [hcompare, hu, hl, P_scaled rh (show 2 ≤ x by linarith), P_scaled rh (by norm_num : (2 : ℝ) ≤ 1500),
    B_total rh hx'', anchor_errors, hJx]

private lemma finish (rh : RiemannHypothesis) (x : ℝ) (hx : 10^7 ≤ x) :
    let a : ℝ := 1500
    let li2 := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
      ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
    let li := fun x : ℝ => li2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t
    let π := fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)
    let D := fun t : ℝ => t - Chebyshev.theta t
    li a - π a - D a / Real.log a + (∫ t in a..x, D t / (t * (Real.log t)^2)) ≤
      Real.sqrt x / Real.log x * (3.9 / Real.log x + 18 / (Real.log x)^2) := by
  dsimp only
  have hi := weighted_upper rh hx
  have hR := R_lower hx
  have hl := Real.log_pos (by linarith : 1 < x)
  have he : Real.sqrt x / Real.log x * (3.9 / Real.log x + 18 / Real.log x^2) =
      G x + (0.3 : ℝ) * R x := by
    unfold G R
    field_simp [hl.ne']
    ring
  rw [he]
  linarith only [hi, hR, anchor_upper]

end ButheWeightedTheta


theorem Conjectures.Goldbach.AlpogeLiuChenButheWeightedThetaDiscrepancy : (let a : ℝ := 1500
  let li2 := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
    ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  let li := fun x : ℝ => li2 + ∫ t in (2 : ℝ)..x, 1 / Real.log t
  let π := fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)
  let D := fun t : ℝ => t - Chebyshev.theta t
  ∀ x : ℝ, 10^7 ≤ x → x ≤ 10^19 →
    li a - π a - D a / Real.log a + (∫ t in a..x, D t / (t * (Real.log t)^2)) ≤
      Real.sqrt x / Real.log x * (3.9 / Real.log x + 18 / (Real.log x)^2)) := by
  exact fun x hx _ => ButheWeightedTheta.finish riemannHypothesis x hx
