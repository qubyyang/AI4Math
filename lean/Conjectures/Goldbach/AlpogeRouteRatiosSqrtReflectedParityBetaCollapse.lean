import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BetaIoi
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinPairing

/- Reuses GouBetaIoi.beta_integrable and GouBetaIoi.beta_eq_gamma from
GouRatiosPointwiseContinuation/BetaIoi.lean, Goldbach commit
a606aaa77dd21fde2bbf4f7ae080ff6d33659ee3. -/

namespace BetaCollapseSmooth

open Complex MeasureTheory Set

noncomputable def f (h : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ (1 / 2 : ℂ) * (1 + (u : ℂ)) ^ (-(3 / 2 : ℂ)) *
    (1 + ((1 / 2 : ℂ) - 3 * (u : ℂ) / (2 * (1 + (u : ℂ)))) / h)

private noncomputable def profile (b a : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ b * (1 + (u : ℂ)) ^ (-a)

private theorem hasMellin_profile (s b a : ℂ) (h₀ : 0 < (s + b).re) (h₁ : (s + b).re < a.re) :
    HasMellin (profile b a) s (Gamma (s + b) * Gamma (a - (s + b)) / Gamma a) := by
  let P := fun u : ℝ => (1 + (u : ℂ)) ^ (-a)
  have hP : HasMellin P (s + b) (Gamma (s + b) * Gamma (a - (s + b)) / Gamma a) :=
    ⟨GouBetaIoi.beta_integrable h₀ h₁, GouBetaIoi.beta_eq_gamma h₀ h₁⟩
  change HasMellin (fun u : ℝ => (u : ℂ) ^ b • P u) s _
  exact ⟨MellinConvergent.cpow_smul.mpr hP.1, (mellin_cpow_smul P s b).trans hP.2⟩

private theorem one_add_ne_zero {u : ℝ} (hu : 0 < u) : (1 + (u : ℂ)) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private theorem f_split {h : ℂ} (hh : h ≠ 0) {u : ℝ} (hu : 0 < u) :
    f h u = (1 + (1 / 2 : ℂ) / h) • profile (1 / 2) (3 / 2) u -
      ((3 / 2 : ℂ) / h) • profile (3 / 2) (5 / 2) u := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hb0 := one_add_ne_zero hu
  have hp : (u : ℂ) ^ (3 / 2 : ℂ) = (u : ℂ) ^ (1 / 2 : ℂ) * u := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.cpow_add _ _ hu0, Complex.cpow_one]
  have hq : (1 + (u : ℂ)) ^ (-(5 / 2 : ℂ)) = (1 + (u : ℂ)) ^ (-(3 / 2 : ℂ)) / (1 + (u : ℂ)) := by
    rw [show (-(5 / 2 : ℂ)) = -(3 / 2) + -1 by norm_num, Complex.cpow_add _ _ hb0,
      Complex.cpow_neg_one]
    simp only [div_eq_mul_inv]
  simp only [f, profile, smul_eq_mul]
  rw [hp, hq]
  field_simp [hh, hb0]
  ring

theorem hasMellin_f {h s : ℂ} (hh : h ≠ 0) (hs : 0 < s.re) (hs' : s.re < 1) :
    HasMellin (f h) s ((h - s) / h * (Gamma (s + 1 / 2) * Gamma (1 - s) / Gamma (3 / 2))) := by
  let P := profile (1 / 2) (3 / 2)
  let Q := profile (3 / 2) (5 / 2)
  let G := Gamma (s + 1 / 2) * Gamma (1 - s) / Gamma (3 / 2)
  let c₀ : ℂ := 1 + (1 / 2 : ℂ) / h
  let c₁ : ℂ := (3 / 2 : ℂ) / h
  have hs₀ : 0 < (s + (1 / 2 : ℂ)).re := by
    norm_num [Complex.add_re, Complex.div_re]
    linarith
  have hP : HasMellin P s G := by
    have h := hasMellin_profile s (1 / 2) (3 / 2) hs₀ (by
      norm_num [Complex.add_re, Complex.div_re]
      linarith)
    simpa only [P, G, show (3 / 2 : ℂ) - (s + 1 / 2) = 1 - s by ring] using h
  have hQbase : HasMellin Q s (Gamma (s + 3 / 2) * Gamma (1 - s) / Gamma (5 / 2)) := by
    have h := hasMellin_profile s (3 / 2) (5 / 2)
      (by norm_num [Complex.add_re, Complex.div_re]; linarith)
      (by norm_num [Complex.add_re, Complex.div_re]; linarith)
    simpa only [Q, show (5 / 2 : ℂ) - (s + 3 / 2) = 1 - s by ring] using h
  have hSnz : s + 1 / 2 ≠ 0 := by
    intro he
    simp only [he, Complex.zero_re, lt_irrefl] at hs₀
  have hQ : HasMellin Q s (((s + 1 / 2) / (3 / 2)) * G) := by
    refine ⟨hQbase.1, hQbase.2.trans ?_⟩
    rw [show s + (3 / 2 : ℂ) = (s + 1 / 2) + 1 by ring,
      Complex.Gamma_add_one _ hSnz, show (5 / 2 : ℂ) = (3 / 2) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num)]
    simp only [G, div_eq_mul_inv, mul_inv_rev]
    ring
  have hc₀ := hasMellin_const_smul hP.1 c₀
  have hc₁ := hasMellin_const_smul hQ.1 c₁
  have hd := hasMellin_sub hc₀.1 hc₁.1
  have hEq : EqOn (f h) (fun u => c₀ • P u - c₁ • Q u) (Ioi 0) :=
    fun _ hu => f_split hh hu
  refine ⟨?_, ?_⟩
  · exact hd.1.congr_fun (fun u hu => congrArg (fun z : ℂ => (u : ℂ) ^ (s - 1) • z)
      (hEq hu).symm) measurableSet_Ioi
  · calc
      mellin (f h) s = mellin (fun u => c₀ • P u - c₁ • Q u) s := by
        exact setIntegral_congr_fun measurableSet_Ioi (fun u hu =>
          congrArg (fun z : ℂ => (u : ℂ) ^ (s - 1) • z) (hEq hu))
      _ = c₀ * G - c₁ * (((s + 1 / 2) / (3 / 2)) * G) := by
        rw [hd.2, hc₀.2, hc₁.2, hP.2, hQ.2]
        simp only [smul_eq_mul]
      _ = _ := by
        change c₀ * G - c₁ * (((s + 1 / 2) / (3 / 2)) * G) = (h - s) / h * G
        dsimp only [c₀, c₁]
        field_simp [hh]
        ring

theorem continuousAt_f (h : ℂ) {x : ℝ} (hx : 0 < x) : ContinuousAt (f h) x := by
  have hxR : 0 < (x : ℂ).re := by simpa only [Complex.ofReal_re] using hx
  have hplusR : 0 < (1 + (x : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hbase : ContinuousAt (fun u : ℝ => (u : ℂ)) x := Complex.continuous_ofReal.continuousAt
  have hplus : ContinuousAt (fun u : ℝ => 1 + (u : ℂ)) x := continuousAt_const.add hbase
  have hp := (continuousAt_cpow_const (a := (x : ℂ)) (b := (1 / 2 : ℂ)) (Or.inl hxR)).comp hbase
  have hq := ContinuousAt.comp (f := fun u : ℝ => 1 + (u : ℂ))
    (continuousAt_cpow_const (b := -(3 / 2 : ℂ)) (Or.inl hplusR)) hplus
  have hratio : ContinuousAt (fun u : ℝ => 3 * (u : ℂ) / (2 * (1 + (u : ℂ)))) x :=
    (continuousAt_const.mul hbase).div (continuousAt_const.mul hplus)
      (mul_ne_zero (by norm_num) (one_add_ne_zero hx))
  exact (hp.mul hq).mul (continuousAt_const.add ((continuousAt_const.sub hratio).div_const h))

end BetaCollapseSmooth

namespace BetaCollapseCutoff

open MeasureTheory Set

noncomputable def g (h : ℂ) (u : ℝ) : ℂ :=
  if u ∈ Ioo (0 : ℝ) 1 then (u : ℂ)^(h - 1/2) * (1 - (u : ℂ))^(-1/2 : ℂ) else 0

private noncomputable def k (h a : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ)^((a + h - 1/2) - 1) * (1 - (u : ℂ))^((1/2 : ℂ) - 1)

private theorem integrand_eq (h a : ℂ) :
    (fun u : ℝ => (u : ℂ)^(a-1) • g h u) = (Ioo (0 : ℝ) 1).indicator (k h a) := by
  funext u
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu]
    have hu₀ : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
    have ha : a - 1 + (h - 1/2) = a + h - 1/2 - 1 := by ring
    have hb : (1/2 : ℂ) - 1 = -1/2 := by ring
    simp only [g, ite_eq_left hu, smul_eq_mul, k, hb]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hu₀, ha]
  · simp [g, hu]

theorem mellin_eq_beta (h a : ℂ) :
    mellin (g h) a = Complex.betaIntegral (a+h-1/2) (1/2) := by
  rw [mellin, integrand_eq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self, Complex.betaIntegral,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  rfl

theorem hasMellin {h a : ℂ} (ha : 0 < (a+h-1/2).re) :
    HasMellin (g h) a (Complex.Gamma (a+h-1/2) * Complex.Gamma (1/2) / Complex.Gamma (a+h)) := by
  have hh : 0 < (1/2 : ℂ).re := by norm_num [Complex.div_re]
  constructor
  · have hk : IntegrableOn (k h a) (Ioo (0 : ℝ) 1) :=
      (Complex.betaIntegral_convergent ha hh).1.mono_set Ioo_subset_Ioc_self
    rw [MellinConvergent, integrand_eq]
    exact (hk.integrable_indicator measurableSet_Ioo).integrableOn
  · rw [mellin_eq_beta, Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hh,
      sub_add_cancel]

theorem norm_mellin_le (h a : ℂ) :
    ‖mellin (g h) a‖ ≤
      ∫ u : ℝ in Ioo (0 : ℝ) 1, u^((a+h-1/2).re-1) * (1-u)^(-1/2 : ℝ) := by
  unfold mellin
  rw [integrand_eq, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hu' : 0 < 1 - u := sub_pos.mpr hu.2
  have hb : (1/2 : ℂ) - 1 = (-1/2 : ℝ) := by norm_num
  have hcast : 1 - (u : ℂ) = ((1-u : ℝ) : ℂ) := by push_cast; rfl
  simp only [k, hcast, hb, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hu', Complex.ofReal_re, Complex.sub_re, Complex.one_re]

theorem norm_mellin_le_vertical {h a : ℂ} (ha : a.re = 1 - h.re/2) :
    ‖mellin (g h) a‖ ≤
      ∫ u : ℝ in Ioo (0 : ℝ) 1, u^((h.re-1)/2) * (1-u)^(-1/2 : ℝ) := by
  have he : (a+h-1/2).re - 1 = (h.re-1)/2 := by
    rw [Complex.sub_re, Complex.add_re, ha]
    norm_num [Complex.div_re]
    ring
  simpa only [he] using norm_mellin_le h a

theorem norm_mellin_le_two {h a : ℂ} (hh : 1 ≤ h.re) (ha : a.re = 1 - h.re/2) :
    ‖mellin (g h) a‖ ≤ 2 := by
  let K (u : ℝ) : ℂ := (u : ℂ)^((1 : ℂ)-1) * (1-(u : ℂ))^((1/2 : ℂ)-1)
  let d (u : ℝ) : ℝ := (1-u)^(-1/2 : ℝ)
  have hhC : 0 < (1/2 : ℂ).re := by norm_num [Complex.div_re]
  have hiK : IntegrableOn K (Ioo (0 : ℝ) 1) :=
    (Complex.betaIntegral_convergent (u := (1 : ℂ)) (by norm_num) hhC).1.mono_set
      Ioo_subset_Ioc_self
  have hKd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : (K u).re = d u := by
    have hcast : 1 - (u : ℂ) = ((1-u : ℝ) : ℂ) := by push_cast; rfl
    have hb : (1/2 : ℂ) - 1 = (-1/2 : ℝ) := by norm_num
    have hu' : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
    simp only [K, d, sub_self, Complex.cpow_zero, one_mul, hcast, hb,
      ← Complex.ofReal_cpow hu', Complex.ofReal_re]
  have hid : IntegrableOn d (Ioo (0 : ℝ) 1) :=
    hiK.re.congr_fun hKd measurableSet_Ioo
  have hB : (∫ u in Ioo (0 : ℝ) 1, K u) = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    change Complex.betaIntegral 1 (1/2) = 2
    rw [Complex.betaIntegral_symm, Complex.betaIntegral_eval_one_right hhC]
    norm_num
  have hd : (∫ u in Ioo (0 : ℝ) 1, d u) = 2 := by
    calc
      _ = ∫ u in Ioo (0 : ℝ) 1, (K u).re :=
        setIntegral_congr_fun measurableSet_Ioo (fun u hu => (hKd u hu).symm)
      _ = (∫ u in Ioo (0 : ℝ) 1, K u).re := by
        exact integral_re hiK
      _ = _ := by rw [hB]; norm_num
  have he : (a+h-1/2).re - 1 = (h.re-1)/2 := by
    rw [Complex.sub_re, Complex.add_re, ha]
    norm_num [Complex.div_re]
    ring
  unfold mellin
  rw [integrand_eq, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [← hd]
  apply norm_integral_le_of_norm_le hid
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) 1) measurableSet_Ioo] with u hu
  have hcast : 1 - (u : ℂ) = ((1-u : ℝ) : ℂ) := by push_cast; rfl
  have hb : (1/2 : ℂ) - 1 = (-1/2 : ℝ) := by norm_num
  have hu' : 0 < 1-u := sub_pos.mpr hu.2
  simp only [k, d, hcast, hb, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hu', Complex.ofReal_re, Complex.sub_re, Complex.one_re]
  rw [← Complex.sub_re, he]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hu'.le _)
    (Real.rpow_le_one hu.1.le hu.2.le (by linarith))

end BetaCollapseCutoff

open Complex MeasureTheory Set Filter

namespace BetaCollapseVertical

private theorem gamma_continuousAt {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.Gamma z := by
  apply (Complex.differentiableAt_Gamma z ?_).continuousAt
  intro n hn
  have he := congrArg Complex.re hn
  simp only [Complex.neg_re, Complex.natCast_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem norm_gamma_le_real {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have h : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos h]
  simp

private theorem gamma_vertical_decay {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖Complex.Gamma z‖ ≤ 3 * Real.Gamma (z.re + 2) / (1 + z.im ^ 2) := by
  let D := ‖z‖ * ‖z + 1‖
  have hzp : 0 < z.re := by linarith
  have hzp' : 0 < (z + 1).re := by simp; linarith
  have hzn : z ≠ 0 := by intro h; simp [h] at hzp
  have hzn' : z + 1 ≠ 0 := by intro h; rw [h, Complex.zero_re] at hzp'; linarith
  have hD₀ : (1 / 2 : ℝ) ≤ D := by
    have h₀ : (1 / 2 : ℝ) ≤ ‖z‖ := hz.trans
      (by simpa only [abs_of_pos hzp] using Complex.abs_re_le_norm z)
    have h₁ : (1 : ℝ) ≤ ‖z + 1‖ :=
      (show (1 : ℝ) ≤ (z + 1).re by simp; linarith).trans
        (by simpa only [abs_of_pos hzp'] using Complex.abs_re_le_norm (z + 1))
    simpa only [mul_one] using mul_le_mul h₀ h₁ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg z)
  have hD₁ : z.im ^ 2 ≤ D := by
    have h₀ := Complex.abs_im_le_norm z
    have h₁ : |z.im| ≤ ‖z + 1‖ := by
      simpa only [Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (z + 1)
    have h := mul_le_mul h₀ h₁ (abs_nonneg _) (norm_nonneg z)
    rwa [← pow_two, sq_abs] at h
  have hD : 1 + z.im ^ 2 ≤ 3 * D := by linarith only [hD₀, hD₁]
  have hRe : (z + 1 + 1).re = z.re + 2 := by simp; ring
  have hGamma : ‖Complex.Gamma z‖ * D ≤ Real.Gamma (z.re + 2) := by
    calc
      _ = ‖Complex.Gamma (z + 1 + 1)‖ := by
        rw [Complex.Gamma_add_one _ hzn', Complex.Gamma_add_one _ hzn]
        simp only [norm_mul, D]
        ring
      _ ≤ _ := by
        rw [← hRe]
        exact norm_gamma_le_real (by rw [hRe]; linarith)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + z.im ^ 2)).mpr
  calc
    _ ≤ ‖Complex.Gamma z‖ * (3 * D) := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
    _ = 3 * (‖Complex.Gamma z‖ * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hGamma (by norm_num)

private theorem gamma_weight {z : ℂ} (hz : 0 < z.re) (c : ℂ) :
    ‖(z + c) * Complex.Gamma z‖ ≤ Real.Gamma (z.re + 1) + ‖c‖ * Real.Gamma z.re := by
  have hzn : z ≠ 0 := by intro h; simp [h] at hz
  have hΓ : ‖Complex.Gamma (z + 1)‖ ≤ Real.Gamma (z.re + 1) := by
    simpa only [Complex.add_re, Complex.one_re] using
      (norm_gamma_le_real (z := z + 1) (by simp; linarith))
  rw [add_mul, ← Complex.Gamma_add_one _ hzn]
  refine (norm_add_le _ _).trans (add_le_add hΓ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_gamma_le_real hz) (norm_nonneg _)

theorem integrable (h : ℂ) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    Integrable (fun y : ℝ =>
      let s := (σ : ℂ) + (y : ℂ) * I
      ((h - s) / h) * (Gamma (s + 1 / 2) * Gamma (1 - s) / Gamma (3 / 2))) := by
  let s := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I
  let C₀ := ‖h‖⁻¹ * ‖Gamma (3 / 2)‖⁻¹
  let C₁ := 3 * Real.Gamma (σ + 1 / 2 + 2)
  let C₂ := Real.Gamma (1 - σ + 1) + ‖h - 1‖ * Real.Gamma (1 - σ)
  have hzR (y : ℝ) : (s y + 1 / 2).re = σ + 1 / 2 := by
    simp [s, Complex.add_re, Complex.mul_re]
  have hzI (y : ℝ) : (s y + 1 / 2).im = y := by
    simp [s, Complex.add_im, Complex.mul_im]
  have htR (y : ℝ) : (1 - s y).re = 1 - σ := by simp [s, Complex.sub_re, Complex.mul_re]
  have hh : Continuous s := by unfold s; fun_prop
  have hg₁ : Continuous (fun y => Gamma (s y + 1 / 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (gamma_continuousAt (z := s y + 1 / 2) (by rw [hzR]; linarith)).comp
      (f := fun x : ℝ => s x + 1 / 2)
      (hh.add continuous_const).continuousAt
  have hg₂ : Continuous (fun y => Gamma (1 - s y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (gamma_continuousAt (z := 1 - s y) (by rw [htR]; linarith)).comp
      (f := fun x : ℝ => 1 - s x)
      (continuous_const.sub hh).continuousAt
  have hc : Continuous (fun y => ((h - s y) / h) * (Gamma (s y + 1 / 2) * Gamma (1 - s y) /
      Gamma (3 / 2))) := ((continuous_const.sub hh).div_const _).mul ((hg₁.mul hg₂).div_const _)
  change Integrable (fun y => ((h - s y) / h) * (Gamma (s y + 1 / 2) * Gamma (1 - s y) /
    Gamma (3 / 2)))
  refine (integrable_inv_one_add_sq.const_mul (C₀ * C₁ * C₂)).mono' hc.aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro y
  have hLeft : ‖Gamma (s y + 1 / 2)‖ ≤ C₁ / (1 + y ^ 2) := by
    simpa only [hzR, hzI, C₁] using
      gamma_vertical_decay (z := s y + 1 / 2) (by rw [hzR]; linarith)
  have hRight : ‖(h - s y) * Gamma (1 - s y)‖ ≤ C₂ := by
    have hb := gamma_weight (z := 1 - s y) (by rw [htR]; linarith) (h - 1)
    rwa [htR, show 1 - s y + (h - 1) = h - s y by ring] at hb
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  calc
    _ = C₀ * (‖Gamma (s y + 1 / 2)‖ * ‖(h - s y) * Gamma (1 - s y)‖) := by
      simp only [C₀, div_eq_mul_inv, norm_mul, norm_inv]
      ring
    _ ≤ C₀ * (C₁ / (1 + y ^ 2) * C₂) := mul_le_mul_of_nonneg_left
      (mul_le_mul hLeft hRight (norm_nonneg _) ((norm_nonneg _).trans hLeft)) hC₀
    _ = _ := by rw [div_eq_mul_inv]; ring

end BetaCollapseVertical

open MeasureTheory

namespace BetaCollapseReflection

theorem integral_reflect (F : ℝ → ℂ) (b : ℝ) :
    (∫ x : ℝ, F (b - x)) = ∫ x : ℝ, F x :=
  integral_sub_left_eq_self F volume b

theorem reflect {F : ℝ → ℂ} (hF : Integrable F) (b : ℝ) :
    Integrable (fun x : ℝ => F (b - x)) ∧ (∫ x : ℝ, F (b - x)) = ∫ x : ℝ, F x :=
  ⟨hF.comp_sub_left b, integral_reflect F b⟩

theorem line_reflect (h : ℂ) (x : ℝ) :
    ((h.re / 2 : ℝ) : ℂ) + ((h.im - x : ℝ) : ℂ) * Complex.I =
      h - (((h.re / 2 : ℝ) : ℂ) + (x : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.sub_re]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_add, Complex.sub_im]

end BetaCollapseReflection

namespace BetaCollapsePhysical

open MeasureTheory Set

noncomputable def target (h : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ)^h / ((Real.sqrt ((1+u)^3*(1-u))) : ℂ) *
    (1+((1/2 : ℂ)-3*(u : ℂ)/(2*(1+(u : ℂ))))/h)

theorem eq_on (h : ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    BetaCollapseCutoff.g h u * BetaCollapseSmooth.f h u = target h u := by
  have hu₀ : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hb : 0 ≤ 1 + u := by linarith [hu.1]
  have hc : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
  have hp : (u : ℂ)^(h-1/2) * (u : ℂ)^(1/2 : ℂ) = (u : ℂ)^h := by
    rw [← Complex.cpow_add _ _ hu₀, sub_add_cancel]
  have hB : 1 + (u : ℂ) = ((1+u : ℝ) : ℂ) := by push_cast; rfl
  have hC : 1 - (u : ℂ) = ((1-u : ℝ) : ℂ) := by push_cast; rfl
  have hExB : (-(3/2 : ℂ)) = ((-(3/2 : ℝ) : ℝ) : ℂ) := by norm_num
  have hExC : (-1/2 : ℂ) = ((-1/2 : ℝ) : ℂ) := by norm_num
  have hR : (1+u)^(-(3/2 : ℝ)) * (1-u)^(-1/2 : ℝ) =
      (Real.sqrt ((1+u)^3*(1-u)))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_nonneg (pow_nonneg hb _) hc),
      Real.mul_rpow (pow_nonneg hb _) hc, ← Real.rpow_natCast_mul hb]
    norm_num
  have harch : (1+(u : ℂ))^(-(3/2 : ℂ)) * (1-(u : ℂ))^(-1/2 : ℂ) =
      (((Real.sqrt ((1+u)^3*(1-u))) : ℂ))⁻¹ := by
    rw [hB, hC, hExB, hExC, ← Complex.ofReal_cpow hb, ← Complex.ofReal_cpow hc,
      ← Complex.ofReal_mul, hR, Complex.ofReal_inv]
  let c := (1+((1/2 : ℂ)-3*(u : ℂ)/(2*(1+(u : ℂ))))/h)
  simp only [BetaCollapseCutoff.g, ite_eq_left hu, BetaCollapseSmooth.f]
  change (u : ℂ)^(h-1/2) * (1-(u : ℂ))^(-1/2 : ℂ) *
    ((u : ℂ)^(1/2 : ℂ) * (1+(u : ℂ))^(-(3/2 : ℂ)) * c) = _
  calc
    _ = ((u : ℂ)^(h-1/2) * (u : ℂ)^(1/2 : ℂ)) *
        ((1+(u : ℂ))^(-(3/2 : ℂ)) * (1-(u : ℂ))^(-1/2 : ℂ)) * c := by ring
    _ = _ := by rw [hp, harch]; rfl

theorem integral_rhs (h : ℂ) :
    (∫ u in Ioi (0 : ℝ), BetaCollapseCutoff.g h u * BetaCollapseSmooth.f h u) =
      ∫ u in Ioo (0 : ℝ) 1, target h u := by
  have hind : (fun u => BetaCollapseCutoff.g h u * BetaCollapseSmooth.f h u) =
      (Ioo (0 : ℝ) 1).indicator (target h) := by
    funext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu, eq_on h hu]
    · simp [BetaCollapseCutoff.g, hu]
  rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]

theorem smooth_continuousOn (h : ℂ) : ContinuousOn (BetaCollapseSmooth.f h) (Icc (0 : ℝ) 1) := by
  intro u hu
  have hu₀ : 0 ≤ (u : ℂ).re := by simpa using hu.1
  have hbase : ContinuousAt (fun t : ℝ => (t : ℂ)) u := Complex.continuous_ofReal.continuousAt
  have hplus : ContinuousAt (fun t : ℝ => 1+(t : ℂ)) u := continuousAt_const.add hbase
  have hpos : 0 < (1+(u : ℂ)).re := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith [hu.1]
  have hp : ContinuousAt (fun t : ℝ => (t : ℂ)^(1/2 : ℂ)) u :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hu₀)
      (by norm_num [Complex.div_re] : 0 < (1/2 : ℂ).re)).comp hbase
  have hq : ContinuousAt (fun t : ℝ => (1+(t : ℂ))^(-(3/2 : ℂ))) u :=
    ContinuousAt.comp' (f := fun t : ℝ => 1+(t : ℂ))
      (continuousAt_cpow_const (b := -(3/2 : ℂ)) (Or.inl hpos)) hplus
  have hq₀ : (1+(u : ℂ)) ≠ 0 := by
    intro h
    simp only [h, Complex.zero_re, lt_irrefl] at hpos
  have hratio : ContinuousAt (fun t : ℝ => 3*(t : ℂ)/(2*(1+(t : ℂ)))) u :=
    (continuousAt_const.mul hbase).div (continuousAt_const.mul hplus)
      (mul_ne_zero (by norm_num) hq₀)
  exact ((hp.mul hq).mul (continuousAt_const.add ((continuousAt_const.sub hratio).div_const h))).continuousWithinAt

theorem integrableOn_target {h : ℂ} (hh : 1 < h.re) :
    IntegrableOn (target h) (Ioo (0 : ℝ) 1) := by
  have hβ : 0 < ((1 : ℂ)+h-1/2).re := by
    norm_num [Complex.sub_re, Complex.add_re, Complex.div_re]
    linarith
  have hi : IntegrableOn (BetaCollapseCutoff.g h) (Ioi (0 : ℝ)) := by
    simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using
      (BetaCollapseCutoff.hasMellin (a := 1) hβ).1
  have hi' : IntegrableOn (BetaCollapseCutoff.g h) (Ioo (0 : ℝ) 1) :=
    hi.mono_set Ioo_subset_Ioi_self
  exact (hi'.mul_continuousOn_of_subset (smooth_continuousOn h) measurableSet_Ioo
    isCompact_Icc Ioo_subset_Icc_self).congr_fun
      (fun u hu => eq_on h hu) measurableSet_Ioo

end BetaCollapsePhysical

namespace BetaCollapseProof

open Complex MeasureTheory Set Filter

noncomputable section

private theorem avoids_gamma_poles {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem gamma_ratio_continuous {A B : ℝ → ℂ}
    (hA : Continuous A) (hB : Continuous B) (ha : ∀ y, 0 < (A y).re)
    (hb : ∀ y, 0 < (B y).re) :
    Continuous (fun y => Gamma (A y) * Gamma (1 / 2) / Gamma (B y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hAc := (Complex.continuousAt_Gamma (A y) (avoids_gamma_poles (ha y))).comp hA.continuousAt
  have hBc := (Complex.continuousAt_Gamma (B y) (avoids_gamma_poles (hb y))).comp hB.continuousAt
  exact (hAc.mul continuousAt_const).div hBc (Gamma_ne_zero_of_re_pos (hb y))

private noncomputable def plusGamma (h s t : ℂ) : ℂ :=
  Gamma (s + 1/2) * Gamma (t + 1/2) / h * (Gamma (1 - s) / Gamma t)

private theorem beta_product {h s t : ℂ} (hh : h ≠ 0) (ht : 0 < t.re) :
    t / h * (Gamma (s+1/2) * Gamma (1-s) / Gamma (3/2)) *
      (Gamma (t+1/2) * Gamma (1/2) / Gamma (t+1)) =
        (2 : ℂ) * plusGamma h s t := by
  have htn : t ≠ 0 := by
    intro he
    simp [he] at ht
  have hg := Gamma_ne_zero_of_re_pos ht
  have hhalf : Gamma (1/2 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num [Complex.div_re])
  rw [Complex.Gamma_add_one t htn, show (3/2 : ℂ) = (1/2 : ℂ) + 1 by norm_num,
    Complex.Gamma_add_one _ (by norm_num)]
  unfold plusGamma
  field_simp [hh, htn, hg, hhalf]

end
end BetaCollapseProof

open Complex MeasureTheory Set Filter BetaCollapseProof

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityBetaCollapse : (by
  classical
  exact
    ∀ h : ℂ, 1 < h.re → h.re ≤ 9/8 →
      let s := fun x : ℝ => ((h.re/2 : ℝ) : ℂ)+(x : ℂ)*Complex.I
      let t := fun x : ℝ => h-s x
      let f := fun x : ℝ =>
        Complex.Gamma (s x+1/2)*Complex.Gamma (t x+1/2)/h *
          (Complex.Gamma (1-s x)/Complex.Gamma (t x)+
            Complex.Gamma (1-t x)/Complex.Gamma (s x))
      let g := fun u : ℝ =>
        (u : ℂ)^h / ((Real.sqrt ((1+u)^3*(1-u))) : ℂ) *
          (1+((1/2 : ℂ)-3*(u : ℂ)/(2*(1+(u : ℂ))))/h)
      MeasureTheory.Integrable f ∧
      MeasureTheory.IntegrableOn g (Set.Ioo (0 : ℝ) 1) ∧
      (∫ x : ℝ, f x)/((2*Real.pi : ℝ) : ℂ) =
        ∫ u : ℝ in Set.Ioo (0 : ℝ) 1, g u) := by
  classical
  intro h hh hh'
  let σ : ℝ := h.re / 2
  let s (y : ℝ) : ℂ := (σ : ℂ) + (y : ℂ) * I
  let t (y : ℝ) : ℂ := h - s y
  let F := BetaCollapseSmooth.f h
  let G := BetaCollapseCutoff.g h
  let P (y : ℝ) := mellin F (s y)
  let Q (y : ℝ) := mellin G (1 - s y)
  let K (y : ℝ) := plusGamma h (s y) (t y)
  let L (y : ℝ) := plusGamma h (t y) (s y)
  let f (y : ℝ) := Gamma (s y+1/2)*Gamma (t y+1/2)/h *
    (Gamma (1-s y)/Gamma (t y) + Gamma (1-t y)/Gamma (s y))
  let g (u : ℝ) := (u : ℂ)^h / ((Real.sqrt ((1+u)^3*(1-u))) : ℂ) *
    (1+((1/2 : ℂ)-3*(u : ℂ)/(2*(1+(u : ℂ))))/h)
  change Integrable f ∧ IntegrableOn g (Ioo (0 : ℝ) 1) ∧
    (∫ x : ℝ, f x)/((2*Real.pi : ℝ) : ℂ) = ∫ u : ℝ in Ioo (0 : ℝ) 1, g u
  have hh0 : h ≠ 0 := by
    intro h0
    norm_num [h0] at hh
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hσ' : σ < 1 := by dsimp [σ]; linarith
  have hs (y : ℝ) : (s y).re = σ := by simp [s, Complex.mul_re]
  have ht (y : ℝ) : (t y).re = σ := by rw [show t y = h - s y by rfl, Complex.sub_re, hs]; dsimp [σ]; ring
  have ha (y : ℝ) : 0 < (1 - s y + h - 1/2).re := by
    rw [show 1 - s y + h - 1/2 = t y + 1/2 by dsimp [t]; ring,
      Complex.add_re, ht]
    norm_num [Complex.div_re]
    linarith
  have hB (y : ℝ) : 0 < (1 - s y + h).re := by
    rw [show 1 - s y + h = t y + 1 by dsimp [t]; ring, Complex.add_re, ht, Complex.one_re]
    linarith
  have hsC : Continuous s := by dsimp [s]; fun_prop
  have hp' (y : ℝ) :
      P y = (h - s y) / h * (Gamma (s y+1/2)*Gamma (1-s y)/Gamma (3/2)) :=
    (BetaCollapseSmooth.hasMellin_f (s := s y) hh0 (by rw [hs]; exact hσ)
      (by rw [hs]; exact hσ')).2
  have hq (y : ℝ) :
      Q y = Gamma (1 - s y + h - 1/2) * Gamma (1/2) / Gamma (1 - s y + h) :=
    (BetaCollapseCutoff.hasMellin (ha y)).2
  have hpI : Integrable P := by
    apply (BetaCollapseVertical.integrable h hσ hσ').congr
    exact Eventually.of_forall fun y => (hp' y).symm
  have hqC : Continuous Q := by
    rw [show Q = fun y => Gamma (1 - s y + h - 1/2) * Gamma (1/2) /
      Gamma (1 - s y + h) by funext y; exact hq y]
    exact gamma_ratio_continuous
      (show Continuous (fun y => 1 - s y + h - 1/2) by fun_prop)
      (show Continuous (fun y => 1 - s y + h) by fun_prop) ha hB
  have hprodI : Integrable (fun y => P y * Q y) :=
    hpI.mul_bdd hqC.aestronglyMeasurable
      (Eventually.of_forall fun y => BetaCollapseCutoff.norm_mellin_le_two
        (h := h) (a := 1 - s y) hh.le (by simp [hs, σ]))
  have hprod (y : ℝ) : P y * Q y = (2 : ℂ) * K y := by
    rw [hp' y, hq y,
      show 1 - s y + h - 1/2 = t y + 1/2 by dsimp [t]; ring,
      show 1 - s y + h = t y + 1 by dsimp [t]; ring]
    exact beta_product hh0 (by rw [ht]; exact hσ)
  have hKI : Integrable K := by
    apply (hprodI.const_mul (1/2 : ℂ)).congr
    exact Eventually.of_forall fun y => by
      change (1/2 : ℂ) * (P y * Q y) = K y
      rw [hprod]
      ring
  have hreflect (y : ℝ) : K (h.im - y) = L y := by
    have hsR : s (h.im - y) = t y := BetaCollapseReflection.line_reflect h y
    have htR : t (h.im - y) = s y := by
      change h - s (h.im - y) = s y
      rw [hsR]
      exact sub_sub_cancel _ _
    simp only [K, L, hsR, htR]
  have hL := BetaCollapseReflection.reflect hKI h.im
  have hLI : Integrable L := hL.1.congr (Eventually.of_forall hreflect)
  have hsum (y : ℝ) : f y = K y + L y := by dsimp [f, K, L, plusGamma]; ring
  have hsumI : Integrable f := (hKI.add hLI).congr (Eventually.of_forall fun y => (hsum y).symm)
  refine ⟨hsumI, BetaCollapsePhysical.integrableOn_target hh, ?_⟩
  have hsumEq : (∫ y, f y) = ∫ y, P y * Q y := by
    calc
      (∫ y, f y) = (∫ y, K y) + ∫ y, L y := by simp_rw [hsum]; exact integral_add hKI hLI
      _ = (2 : ℂ) * (∫ y, K y) := by
        rw [show (∫ y, L y) = ∫ y, K y by simpa only [hreflect] using hL.2, two_mul]
      _ = ∫ y, P y * Q y := by rw [← integral_const_mul]; simp only [hprod]
  have hFc : MellinConvergent F (σ : ℂ) :=
    (BetaCollapseSmooth.hasMellin_f (s := (σ : ℂ)) hh0 (by simpa using hσ) (by simpa using hσ')).1
  have hGc : MellinConvergent G ((1-σ : ℝ) : ℂ) :=
    (BetaCollapseCutoff.hasMellin (h := h) (a := ((1-σ : ℝ) : ℂ)) (by
      norm_num [Complex.sub_re, Complex.add_re, Complex.div_re]
      dsimp [σ]
      linarith)).1
  have hpair := GouMellinPairing.pairing (1-σ) G F hGc (by simpa using hFc)
    (by simpa [VerticalIntegrable, P, s] using hpI)
    (fun x hx => BetaCollapseSmooth.continuousAt_f h hx)
  rw [← integral_neg_eq_self] at hpair
  have hshift (y : ℝ) : (((1-σ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) = 1 - s y := by
    dsimp [s]
    push_cast
    ring
  simp_rw [hshift, sub_sub_cancel, mul_comm (mellin G _)] at hpair
  change ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ y, P y * Q y) =
    ∫ u in Ioi (0 : ℝ), G u * F u at hpair
  calc
    (∫ x, f x)/((2*Real.pi : ℝ) : ℂ) =
        ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ x, P x * Q x) := by rw [hsumEq]; push_cast; ring
    _ = ∫ u in Ioi (0 : ℝ), G u * F u := hpair
    _ = ∫ u in Ioo (0 : ℝ) 1, g u := BetaCollapsePhysical.integral_rhs h
