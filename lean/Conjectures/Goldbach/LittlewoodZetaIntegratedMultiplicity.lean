import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaZeroCounting
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisHorizontalLogMean

section

noncomputable section
open Complex Real Set Filter Metric MeasureTheory
open scoped Topology Interval
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

private theorem hasDerivAt_real_log_norm {g : ℝ → ℂ} {x : ℝ} {v : ℂ} (hg : HasDerivAt g v x)
    (hn : g x ≠ 0) : HasDerivAt (fun y => Real.log ‖g y‖) (v/g x).re x := by
  have hratio := hg.div_const (g x)
  have hlog := hratio.clog_real (by rw [div_self hn]; exact Complex.one_mem_slitPlane)
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hlog).add_const (Real.log ‖g x‖)
  have hfun : (fun y => Real.log ‖g y‖) =ᶠ[𝓝 x]
      (fun y => (Complex.log (g y/g x)).re + Real.log ‖g x‖) := by
    filter_upwards [hg.continuousAt.eventually_ne hn] with y hy
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hn)]
    ring
  apply (hr.congr_of_eventuallyEq hfun).congr_deriv
  change ((v/g x)/(g x/g x)).re = _
  rw [div_self hn, div_one]

private theorem abs_log_norm_zeta_two_le (t : ℝ) :
    |Real.log ‖riemannZeta ((2 : ℂ)+(t : ℂ)*I)‖| ≤ Real.log 2 := by
  have hlo : (2:ℝ)⁻¹ ≤ ‖riemannZeta ((2 : ℂ)+(t : ℂ)*I)‖ := by
    convert norm_riemannZeta_ge_of_one_lt_re (by norm_num : (1:ℝ)<2) t using 1
    norm_num
  have hhi : ‖riemannZeta ((2 : ℂ)+(t : ℂ)*I)‖ ≤ 2 := by
    convert norm_riemannZeta_le_of_one_lt_re (by norm_num : (1:ℝ)<2) t using 1
    norm_num
  exact abs_le.mpr ⟨(Real.log_inv _).symm.le.trans (Real.log_le_log (by norm_num) hlo),
    Real.log_le_log (by linarith) hhi⟩

private theorem logMean_disk_geometry {T : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (2+(T:ℂ)*I) (7/4)) :
    1/4 ≤ z.re ∧ T-7/4 ≤ z.im ∧ z.im ≤ T+7/4 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h₁ := (Complex.abs_re_le_norm (z-(2+(T:ℂ)*I))).trans hz
  have h₂ := (Complex.abs_im_le_norm (z-(2+(T:ℂ)*I))).trans hz
  simp at h₁ h₂
  rcases abs_le.mp h₁ with ⟨h₁,_⟩
  rcases abs_le.mp h₂ with ⟨h₂,h₃⟩
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem analyticOnNhd_zeta_logMean {T : ℝ} (hT : 8 ≤ T) :
    AnalyticOnNhd ℂ riemannZeta (closedBall (2+(T:ℂ)*I) (7/4)) := by
  intro z hz
  apply (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) z
  intro he
  have h := (logMean_disk_geometry hz).2.1
  change z = 1 at he
  rw [he, Complex.one_im] at h
  linarith

private theorem zeta_logMean_disk_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : ℝ}, 8 ≤ T →
      ∀ z ∈ sphere (2+(T:ℂ)*I) (7/4),
      ‖riemannZeta z / riemannZeta (2+(T:ℂ)*I)‖ ≤ K*(T+4) := by
  obtain ⟨A,hA,HA⟩ := norm_riemannZeta_critical_strip_le_of_two_le (ε:=1/2) (by norm_num)
  obtain ⟨B,hB,HB⟩ := norm_riemannZeta_re_ge_one_le
  refine ⟨2*(1+A+B), by linarith, ?_⟩
  intro T hT z hz
  obtain ⟨hr,hi,hj⟩ := logMean_disk_geometry (sphere_subset_closedBall hz)
  have hi₀ : 2 ≤ |z.im| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hi' : |z.im| ≤ T + 7/4 := by rwa [abs_of_nonneg (by linarith)]
  have hzn : ‖riemannZeta z‖ ≤ (1+A+B)*(T+4) := by
    rcases le_or_gt 1 z.re with h | h
    · have H := HB h hi₀
      rw [Complex.re_add_im] at H
      have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < |z.im|+2)
      nlinarith only [H, mul_le_mul_of_nonneg_left (show Real.log (|z.im|+2) ≤ T+4 by linarith) hB.le,
        mul_nonneg (by linarith : 0≤1+A) (by linarith : 0≤T+4)]
    · have H := HA (show z.re ∈ Icc 0 1 from ⟨by linarith,h.le⟩) hi₀
      rw [Complex.re_add_im] at H
      have hp : |z.im|^((1-z.re)/2+1/2) ≤ |z.im| :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1-z.re)/2+1/2≤1)).trans_eq (Real.rpow_one _)
      nlinarith only [H,mul_le_mul_of_nonneg_left (hp.trans hi') hA.le,
        mul_nonneg (by linarith : 0≤1+B) (by linarith : 0≤T+4),hA.le]
  have hlo : 1/2 ≤ ‖riemannZeta (2+(T:ℂ)*I)‖ := by
    convert norm_riemannZeta_ge_of_one_lt_re (by norm_num : (1:ℝ)<2) T using 1
    norm_num
  rw [norm_div,div_le_iff₀ (by linarith)]
  nlinarith only [hzn, mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ 2*(1+A+B)*(T+4) by positivity)]

private theorem continuousAt_zeta_horizontalLogMean {T : ℝ} (hT : 8 ≤ T) :
    ContinuousAt (horizontalLogMean riemannZeta) T := by
  obtain ⟨K,hK,HK⟩ := zeta_logMean_disk_bound
  apply continuousAt_horizontalLogMean (M:=K*(T+4)) (by positivity)
    (analyticOnNhd_zeta_logMean hT) (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simp))
  exact HK hT

private theorem zeta_horizontalLogMean_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {T : ℝ}, 8 ≤ T →
      |horizontalLogMean riemannZeta T| ≤ C*(1+Real.log (T+4)) := by
  obtain ⟨K,hK,HK⟩ := zeta_logMean_disk_bound
  obtain ⟨C,hC,HC⟩ := abs_horizontalLogMean_le
  have hk₀ : 0<K := by linarith
  have hlogK := Real.log_nonneg hK
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨C*(1+Real.log 2+Real.log K),by positivity,?_⟩
  intro T hT
  let c : ℂ := 2+(T:ℂ)*I
  have hsep : ∀ u∈zeroSet riemannZeta c (13/8), 1≤‖c-u‖ := by
    intro u hu
    have hr : u.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re_bridge h (mem_zeroSet.mp hu).2
    have H := (Complex.abs_re_le_norm (c-u))
    have h := (le_abs_self (c-u).re).trans H
    simp [c] at h
    linarith
  have H := HC (f:=riemannZeta) (T:=T) (M:=K*(T+4))
    (one_le_mul_of_one_le_of_one_le hK (by linarith))
    (analyticOnNhd_zeta_logMean hT) (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simp)) (HK hT) hsep
  have hlogc : |Real.log ‖riemannZeta c‖| ≤ Real.log 2 := abs_log_norm_zeta_two_le T
  change |horizontalLogMean riemannZeta T| ≤ C*(|Real.log ‖riemannZeta c‖|+Real.log (K*(T+4))) at H
  rw [Real.log_mul hk₀.ne' (by linarith)] at H
  have htlog := Real.log_nonneg (by linarith : 1 ≤ T+4)
  apply H.trans
  calc
    _ ≤ C*((1+Real.log 2+Real.log K)*(1+Real.log (T+4))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith only [hlogc,mul_nonneg (add_nonneg hlog2.le hlogK) htlog]
    _ = _ := by ring

private theorem hasDerivAt_vertical_log_norm {f : ℂ → ℂ} {x t : ℝ}
    (hd : DifferentiableAt ℂ f ((x:ℂ)+(t:ℂ)*I)) (hn : f ((x:ℂ)+(t:ℂ)*I) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log ‖f ((x:ℂ)+(u:ℂ)*I)‖)
      (-(deriv f ((x:ℂ)+(t:ℂ)*I) / f ((x:ℂ)+(t:ℂ)*I)).im) t := by
  let z : ℂ := (x:ℂ)+(t:ℂ)*I
  let g (w : ℂ) := f ((x:ℂ)+w*I)
  have hlin : HasDerivAt (fun w : ℂ => (x:ℂ)+w*I) I (t:ℂ) :=
    (((hasDerivAt_id _).mul_const I).const_add _).congr_deriv (by simp)
  have hg : HasDerivAt g (deriv f z * I) (t:ℂ) := hd.hasDerivAt.comp (t:ℂ) hlin
  have hnorm := hasDerivAt_real_log_norm hg.comp_ofReal hn
  apply hnorm.congr_deriv
  rw [mul_div_right_comm, Complex.mul_I_re]

private theorem hasDerivAt_rectangle_integral {F D : ℝ → ℝ → ℝ} {T a b : ℝ} {J : Set ℝ}
    (hab : a≤b) (hj : J∈𝓝 T) (hc : IsCompact J)
    (hF : ContinuousOn (fun p : ℝ×ℝ => F p.2 p.1) (Icc a b ×ˢ J))
    (hD : ContinuousOn (fun p : ℝ×ℝ => D p.2 p.1) (Icc a b ×ˢ J))
    (hder : ∀ x ∈ Icc a b, ∀ t ∈ J, HasDerivAt (fun u => F u x) (D t x) t) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, D T x) T := by
  have hslice {f : ℝ → ℝ → ℝ} (h : ContinuousOn (fun p : ℝ×ℝ => f p.2 p.1) (Icc a b ×ˢ J))
      {t : ℝ} (ht : t ∈ J) : ContinuousOn (f t) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact h.comp (f:=fun x : ℝ => (x,t)) (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,ht⟩)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hD
  have hT := mem_of_mem_nhds hj
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=F) (F':=D) (a:=a) (b:=b) (bound:=fun _ => M) hj
    ((show ∀ᶠ t in 𝓝 T, t∈J from hj).mono fun t ht => ((hslice hF ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hslice hF hT).intervalIntegrable
    (((hslice hD hT).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc) ?_
    intervalIntegrable_const ?_).2
  · exact ae_of_all _ fun x hx t ht => hM (x,t) ⟨(uIcc_of_le hab) ▸ uIoc_subset_uIcc hx,ht⟩
  · exact ae_of_all _ fun x hx => hder x ((uIcc_of_le hab) ▸ uIoc_subset_uIcc hx)

private theorem hasDerivAt_zeta_horizontalLogMean {T : ℝ} (hT : 0<T) (hno : ¬ IsZeroOrdinate T) :
    HasDerivAt (horizontalLogMean riemannZeta)
      (Real.pi * argumentS T - (riemannZeta (2+(T:ℂ)*I)).arg) T := by
  obtain ⟨δ,hδ,H⟩ := exists_zeta_zeroFree_horizontal_rectangle hT hno
  let X := Icc (1/2:ℝ) 2
  let J := Icc (T-δ) (T+δ)
  let Z (p : ℝ×ℝ) : ℂ := (p.1:ℂ)+(p.2:ℂ)*I
  let F (t x : ℝ) := Real.log ‖riemannZeta (Z (x,t))‖
  let D (t x : ℝ) := -(deriv riemannZeta (Z (x,t)) / riemannZeta (Z (x,t))).im
  have hmap : Continuous Z :=
    (Complex.continuous_ofReal.comp continuous_fst).add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have HF : ContinuousOn (fun p : ℝ×ℝ => Real.log ‖riemannZeta (Z p)‖) (X ×ˢ J) := by
    intro p hp
    have hz : ContinuousAt (fun q => riemannZeta (Z q)) p :=
      ContinuousAt.comp (f:=Z) (differentiableAt_riemannZeta (H p hp).1).continuousAt hmap.continuousAt
    exact (hz.norm.log (norm_ne_zero_iff.mpr (H p hp).2)).continuousWithinAt
  have HD : ContinuousOn (fun p : ℝ×ℝ => D p.2 p.1) (X ×ˢ J) :=
    (continuousOn_im_zeta_logDeriv H).neg
  have hj : J ∈ 𝓝 T := Icc_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
  have h := hasDerivAt_rectangle_integral (F:=F) (D:=D) (by norm_num : (1/2:ℝ)≤2)
    hj isCompact_Icc HF HD (by
      intro x hx t ht
      have hh := H (x,t) ⟨hx,ht⟩
      exact hasDerivAt_vertical_log_norm (f:=riemannZeta) (x:=x) (t:=t)
        (differentiableAt_riemannZeta hh.1) hh.2)
  apply h.congr_deriv
  rw [argumentS_eq_argumentSApprox_of_not_isZeroOrdinate hT hno,argumentSApprox]
  dsimp only [D,Z]
  rw [intervalIntegral.integral_neg]
  field_simp [Real.pi_ne_zero]
  ring

private theorem norm_LSeries_two_le {a : ℕ→ℂ} {M : ℝ} (ha : ∀ n,‖a n‖≤M)
    {s : ℂ} (hs : s.re=2) : ‖LSeries a s‖≤M*(π^2/6) := by
  have H (n : ℕ) : ‖LSeries.term a s n‖≤M*(1/(n:ℝ)^2) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne',norm_div,Complex.norm_natCast_cpow_of_pos hn,hs,Real.rpow_two,mul_one_div]
      exact div_le_div_of_nonneg_right (ha n) (sq_nonneg _)
  have hb := hasSum_zeta_two.summable.mul_left M
  have hsum := hb.of_nonneg_of_le (fun n => norm_nonneg _) H
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum H hb).trans_eq
  rw [tsum_mul_left,hasSum_zeta_two.tsum_eq]

private theorem logZeta_im_two {s : ℂ} (hs : s.re=2) : (logZeta s).im=(riemannZeta s).arg := by
  have hσ : 1<s.re := by linarith
  have h := norm_LSeries_two_le norm_logZetaCoeff_le_one hs
  rw [←logZeta_eq_LSeries hσ,one_mul] at h
  have hpi := mul_le_mul_of_nonneg_left Real.pi_le_four Real.pi_pos.le
  have hp : π^2/6<π := by nlinarith only [Real.pi_pos,hpi]
  have him := (Complex.abs_im_le_norm (logZeta s)).trans_lt (h.trans_lt hp)
  have hz := Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le
  rw [exp_logZeta hσ] at hz
  simpa only [Complex.log_im] using (congrArg Complex.im hz).symm

private noncomputable def primitiveCoeff (n : ℕ) : ℂ := -logZetaCoeff n/(Real.log n:ℂ)

private theorem norm_primitiveCoeff_le (n : ℕ) : ‖primitiveCoeff n‖≤1/Real.log 2 := by
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt n 1 with hn|hn
  · interval_cases n <;> simp [primitiveCoeff,h₂.le]
  · have hlog : Real.log 2≤Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [primitiveCoeff,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (h₂.trans_le hlog).le]
    exact div_le_div₀ zero_le_one (norm_logZetaCoeff_le_one n) h₂ hlog

private noncomputable def logZetaPrimitive (s : ℂ) := LSeries primitiveCoeff s

private theorem hasDerivAt_logZetaPrimitive {s : ℂ} (hs : 1<s.re) :
    HasDerivAt logZetaPrimitive (logZeta s) s := by
  have hab : LSeries.abscissaOfAbsConv primitiveCoeff≤(1:EReal) := by
    have h := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f:=primitiveCoeff) (x:=0)
      ⟨1/Real.log 2,fun n _ => by simpa using norm_primitiveCoeff_le n⟩
    simpa using h
  have H := hasDerivAt_LSeries (f:=primitiveCoeff) (s:=s) (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  apply H.congr_deriv
  rw [logZeta_eq_LSeries hs]
  apply LSeries_congr _ s
  intro n hn
  by_cases h : n=1
  · simp [h,primitiveCoeff,logZetaCoeff]
  · have hnat : 2≤n := by omega
    have hL : 0<Real.log n := Real.log_pos (by exact_mod_cast hnat)
    have he : Complex.log (n:ℂ)=(Real.log n:ℂ) := by rw [←Complex.ofReal_natCast,Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [primitiveCoeff,he]
    have hn₀ := Complex.ofReal_ne_zero.mpr hL.ne'
    calc _ = ((Real.log n:ℂ)*logZetaCoeff n)/(Real.log n:ℂ) := by ring
         _ = _ := mul_div_cancel_left₀ _ hn₀

private noncomputable def argZetaPrimitive (t : ℝ) := -(logZetaPrimitive (2+t*I)).re

private theorem hasDerivAt_argZetaPrimitive (t : ℝ) :
    HasDerivAt argZetaPrimitive (riemannZeta (2+t*I)).arg t := by
  let s := (2:ℂ)+t*I
  have hs : s.re=2 := by simp [s]
  have hh := hasDerivAt_logZetaPrimitive (by linarith : 1<s.re)
  have hlin : HasDerivAt (fun w : ℂ => (2:ℂ)+w*I) I (t:ℂ) := by
    simpa using (((hasDerivAt_id (t:ℂ)).mul_const I).const_add (2:ℂ))
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hh.comp (t:ℂ) hlin).comp_ofReal)
  apply H.neg.congr_deriv
  simp only [Complex.reCLM_apply,Complex.mul_I_re,neg_neg]; exact logZeta_im_two hs

private theorem abs_argZetaPrimitive_le (t : ℝ) : |argZetaPrimitive t|≤π^2/(6*Real.log 2) := by
  have hh := norm_LSeries_two_le norm_primitiveCoeff_le
    (s:=(2:ℂ)+t*I) (by simp)
  rw [argZetaPrimitive,abs_neg]
  exact (Complex.abs_re_le_norm _).trans (hh.trans_eq (by ring))

private theorem continuous_arg_riemannZeta_two : Continuous (fun t : ℝ => (riemannZeta (2+t*I)).arg) := by
  have he (t : ℝ) : (riemannZeta (2+t*I)).arg=(logZeta (2+t*I)).im := (logZeta_im_two (by simp)).symm
  simp_rw [he]; apply Complex.continuous_im.comp
  apply continuous_iff_continuousAt.mpr; intro t
  exact ContinuousAt.comp (f:=fun t : ℝ => (2:ℂ)+t*I)
    (hasDerivAt_logZeta (by simp : 1<((2:ℂ)+t*I).re)).continuousAt (by fun_prop)

private theorem integral_arg_riemannZeta_two (a b : ℝ) :
    (∫ t in a..b,(riemannZeta (2+t*I)).arg)=argZetaPrimitive b-argZetaPrimitive a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_argZetaPrimitive t)
    (continuous_arg_riemannZeta_two.intervalIntegrable a b)

private theorem abs_integral_arg_riemannZeta_two_le (a b : ℝ) :
    |∫ t in a..b,(riemannZeta (2+t*I)).arg|≤π^2/(3*Real.log 2) := by
  rw [integral_arg_riemannZeta_two]
  exact (abs_sub ..).trans ((add_le_add (abs_argZetaPrimitive_le b) (abs_argZetaPrimitive_le a)).trans_eq (by ring))

private theorem intervalIntegrable_argumentS {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable argumentS volume a b := by
  have hN : Monotone (fun t => (zeroCountUpTo t:ℝ)) := fun i j hij => by
    change (zeroCountUpTo i : ℝ) ≤ (zeroCountUpTo j : ℝ)
    exact_mod_cast zeroCountUpTo_mono hij
  let A (t : ℝ) := ((-1/2:ℂ)+(t:ℂ)*I).arg
  let G (t : ℝ) := stirlingLogGamma ((5/4:ℂ)+((t/2:ℝ):ℂ)*I)
  have hA : IntervalIntegrable A volume a b := by
    rw [intervalIntegrable_iff,uIoc_of_le hab]
    apply Integrable.of_bound (C:=Real.pi)
    · exact (Complex.measurable_arg.comp (by fun_prop : Measurable (fun t : ℝ => (-1/2:ℂ)+(t:ℂ)*I))).aestronglyMeasurable
    · exact ae_of_all _ (fun t => (Complex.abs_arg_le_pi _))
  have hG : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.comp (f:=fun t : ℝ => (5/4:ℂ)+((t/2:ℝ):ℂ)*I)
      (hasDerivAt_stirlingLogGamma (Or.inl (by simp) : (5/4:ℂ)+((t/2:ℝ):ℂ)*I ∈ Complex.slitPlane)).continuousAt
    fun_prop
  have hlin : Continuous (fun t : ℝ => (t/(2*Real.pi))*Real.log Real.pi) := by fun_prop
  have H := (hN.intervalIntegrable (a:=a) (b:=b) (μ:=volume)).sub
    (((hA.const_mul (1/Real.pi)).add (((Complex.continuous_im.comp hG).intervalIntegrable a b).const_mul (1/Real.pi))).sub
      (hlin.intervalIntegrable a b))
  apply H.congr_uIoo
  intro t ht
  rw [uIoo_of_le hab] at ht
  have hz := zeroCountUpTo_eq_stirling_add_argumentS (ha.trans_lt ht.1)
  change (zeroCountUpTo t:ℝ)-_ = argumentS t
  dsimp [A,G] at *
  linarith only [hz]

private def integratedArgument (T : ℝ) : ℝ := ∫ t in (0:ℝ)..T, argumentS t

private theorem integratedArgument_increment {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
    Real.pi*(integratedArgument b-integratedArgument a) =
      (horizontalLogMean riemannZeta b + argZetaPrimitive b) -
      (horizontalLogMean riemannZeta a + argZetaPrimitive a) := by
  let E := Complex.im '' {ρ ∈ CriticalStripZeros | ρ.im ∈ Icc a b}
  have hfin : E.Finite := (criticalStripZeros_strip_finite a b).image _
  have hI := intervalIntegrable_argumentS (by linarith : 0 ≤ a) hab
  have H := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => horizontalLogMean riemannZeta t + argZetaPrimitive t)
    (fun t => Real.pi*argumentS t) hab hfin.countable
    (fun t ht => ((continuousAt_zeta_horizontalLogMean (ha.trans ht.1)).add
      (hasDerivAt_argZetaPrimitive t).continuousAt).continuousWithinAt)
    (by
      intro t ht
      have hn : ¬ IsZeroOrdinate t := by
        rintro ⟨ρ,hρ,he⟩
        exact ht.2 ⟨ρ,⟨hρ,he ▸ ⟨ht.1.1.le,ht.1.2.le⟩⟩,he⟩
      exact ((hasDerivAt_zeta_horizontalLogMean (by linarith [ht.1.1]) hn).add
        (hasDerivAt_argZetaPrimitive t)).congr_deriv (by ring))
    (hI.const_mul _)
  rw [intervalIntegral.integral_const_mul] at H
  unfold integratedArgument
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_argumentS le_rfl (by linarith : 0≤a)) hI, add_sub_cancel_left]
  exact H

private theorem integratedArgument_abs_le_log :
    ∃ C : ℝ, 0<C ∧ ∀ {T : ℝ}, 8≤T → |integratedArgument T| ≤ C*Real.log T := by
  obtain ⟨D,hD,HD⟩ := zeta_horizontalLogMean_bound
  let B := |Real.pi * integratedArgument 8| + |horizontalLogMean riemannZeta 8| +
    Real.pi^2/(3*Real.log 2)
  have hB : 0≤B := by dsimp [B]; positivity
  have hp := Real.pi_pos
  refine ⟨(B+3*D)/Real.pi, by positivity, ?_⟩
  intro T hT
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_d9.le.trans (by linarith))
  have hlog : Real.log (T+4) ≤ 2*Real.log T := by
    rw [show (2:ℝ)*Real.log T=Real.log (T^2) by simp]
    apply Real.log_le_log (by linarith)
    nlinarith
  have H := integratedArgument_increment (a:=8) le_rfl hT
  have he : Real.pi*integratedArgument T =
      (Real.pi*integratedArgument 8-horizontalLogMean riemannZeta 8)+
      horizontalLogMean riemannZeta T + (argZetaPrimitive T-argZetaPrimitive 8) := by linarith
  have he' := abs_add_le ((Real.pi*integratedArgument 8-horizontalLogMean riemannZeta 8)+
      horizontalLogMean riemannZeta T) (argZetaPrimitive T-argZetaPrimitive 8)
  have hi := abs_integral_arg_riemannZeta_two_le 8 T
  rw [integral_arg_riemannZeta_two] at hi
  have hbound : |Real.pi*integratedArgument T| ≤ B + D*(1+Real.log (T+4)) := by
    rw [he]
    dsimp [B]
    linarith only [he', abs_add_le (Real.pi*integratedArgument 8-horizontalLogMean riemannZeta 8)
      (horizontalLogMean riemannZeta T), abs_sub (Real.pi*integratedArgument 8) (horizontalLogMean riemannZeta 8), HD hT, hi]
  rw [abs_mul, abs_of_pos hp] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm _ Real.pi]
  nlinarith only [hbound, mul_le_mul_of_nonneg_left hlog hD.le,
    mul_le_mul_of_nonneg_left hl hB, mul_le_mul_of_nonneg_left hl hD.le]

end

end

open MeasureTheory AnalyticNumberTheory.RiemannZeta

private noncomputable def mainTerm (t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1)) + 7 / 8

private noncomputable def countRemainder (t : ℝ) : ℝ := (zeroCountUpTo t : ℝ) - mainTerm t

private theorem countRemainder_integrable {T : ℝ} (hT : 2 ≤ T) :
    IntervalIntegrable countRemainder volume 2 T := by
  have hc : Monotone (fun t => (zeroCountUpTo t : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (zeroCountUpTo_mono h)
  have hm : ContinuousOn mainTerm (Set.Icc 2 T) := by
    unfold mainTerm
    have hd : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hlog : ContinuousOn (fun t : ℝ => Real.log (t / (2 * Real.pi * Real.exp 1)))
        (Set.Icc 2 T) :=
      (continuous_id.div_const _).continuousOn.log
        (fun t ht => (div_pos (show 0 < t by linarith [ht.1]) hd).ne')
    exact (((continuous_id.div_const _).continuousOn).mul hlog).add continuousOn_const
  exact hc.intervalIntegrable.sub (hm.intervalIntegrable_of_Icc hT)

private theorem argumentIntegral_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T →
      |∫ t in (2 : ℝ)..T, argumentS t| ≤ B * Real.log T := by
  obtain ⟨A, hA, hlarge⟩ := integratedArgument_abs_le_log
  let K := (∫ t in (2 : ℝ)..8, |argumentS t|) + |integratedArgument 2|
  have hK : 0 ≤ K := add_nonneg
    (intervalIntegral.integral_nonneg (by norm_num) (fun t _ => abs_nonneg (argumentS t)))
    (abs_nonneg _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + K / Real.log 2, by positivity, fun T hT => ?_⟩
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  have hscale : K ≤ K / Real.log 2 * Real.log T := by
    calc
      K = K / Real.log 2 * Real.log 2 := (div_mul_cancel₀ K hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (div_nonneg hK hlog2.le)
  have harg := intervalIntegrable_argumentS (by norm_num : (0 : ℝ) ≤ 2) hT
  by_cases h8 : 8 ≤ T
  · have hsplit : (∫ t in (2 : ℝ)..T, argumentS t) =
        integratedArgument T - integratedArgument 2 := by
      unfold integratedArgument
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_argumentS (a := 0) le_rfl (by norm_num)) harg, add_sub_cancel_left]
    rw [hsplit, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hlarge h8)
      ((le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by norm_num)
        (fun t _ => abs_nonneg (argumentS t)))).trans hscale))
  · have htail := (intervalIntegrable_argumentS
        (by linarith : (0 : ℝ) ≤ T) (le_of_not_ge h8)).abs
    have hshort : (∫ t in (2 : ℝ)..T, |argumentS t|) ≤
        ∫ t in (2 : ℝ)..8, |argumentS t| := by
      rw [← intervalIntegral.integral_add_adjacent_intervals harg.abs htail]
      exact le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg (le_of_not_ge h8) (fun t _ => abs_nonneg _))
    rw [add_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs hT).trans
      (hshort.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
        (hscale.trans (le_add_of_nonneg_left (mul_nonneg hA.le (hlog2.le.trans hlog))))))

private theorem countRemainder_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      |∫ t in (2 : ℝ)..T, countRemainder t| ≤ C * Real.log T := by
  obtain ⟨D, hD, herror⟩ := riemannVonMangoldt_explicit
  obtain ⟨B, hB, hargument⟩ := argumentIntegral_bound
  refine ⟨D + B, by positivity, fun T hT => ?_⟩
  have harg := intervalIntegrable_argumentS (by norm_num : (0 : ℝ) ≤ 2) hT
  have herr := (countRemainder_integrable hT).sub harg
  have hTpos : 0 < T := by linarith
  have hv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 2 T) := by
    refine continuousOn_inv₀.mono ?_
    intro t ht
    exact (show 0 < t by linarith [ht.1]).ne'
  have hinv := hv.intervalIntegrable_of_Icc (μ := volume) hT
  have hbound : |∫ t in (2 : ℝ)..T, countRemainder t - argumentS t| ≤ D * Real.log T := calc
    _ ≤ ∫ t in (2 : ℝ)..T, |countRemainder t - argumentS t| :=
      intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ t in (2 : ℝ)..T, D * t⁻¹ := by
      apply intervalIntegral.integral_mono_on hT herr.abs (hinv.const_mul D)
      intro t ht
      rw [← div_eq_mul_inv, countRemainder, sub_sub]
      exact herror t ht.1
    _ = D * (Real.log T - Real.log 2) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) hTpos,
        Real.log_div hTpos.ne' (by norm_num)]
    _ ≤ D * Real.log T :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg (by norm_num))) hD.le
  have heq : (∫ t in (2 : ℝ)..T, countRemainder t) =
      (∫ t in (2 : ℝ)..T, countRemainder t - argumentS t) +
      (∫ t in (2 : ℝ)..T, argumentS t) := by
    rw [intervalIntegral.integral_sub (countRemainder_integrable hT) harg, sub_add_cancel]
  rw [heq, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hbound (hargument T hT))

private noncomputable def zerosThrough (T : ℝ) : Finset ℂ := by
  classical
  exact (criticalStripZeros_strip_finite 0 T).toFinset.filter (fun ρ => 0 < ρ.im)

private theorem mem_zerosThrough {T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosThrough T ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0 := by
  classical
  simp only [zerosThrough, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, mem_criticalStripZeros, Set.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hz, hr, hr'⟩, _, hT⟩, hi⟩
    exact ⟨hr, hr', hi, hT, hz⟩
  · rintro ⟨hr, hr', hi, hT, hz⟩
    exact ⟨⟨⟨hz, hr, hr'⟩, hi.le, hT⟩, hi⟩

theorem Conjectures.Goldbach.LittlewoodZetaIntegratedMultiplicity : (by
  classical
  exact
    ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 2≤T → ∃ Z : Finset ℂ,
        (∀ ρ : ℂ, ρ ∈ Z ↔ 0<ρ.re ∧ ρ.re<1 ∧ 0<ρ.im ∧ ρ.im≤T ∧ riemannZeta ρ=0) ∧
        |∫ t in (2 : ℝ)..T,
          (((∑ ρ ∈ Z.filter (fun ρ => ρ.im≤t), analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
            ((t/(2*Real.pi))*Real.log (t/(2*Real.pi*Real.exp 1)) + (7 : ℝ)/8))| ≤ C*Real.log T) := by
  classical
  obtain ⟨C, hC, hbound⟩ := countRemainder_integral_bound
  refine ⟨C, hC, fun T hT => ⟨zerosThrough T, fun _ => mem_zerosThrough, ?_⟩⟩
  convert hbound T hT using 2
  apply intervalIntegral.integral_congr
  intro t ht
  have htT : t ≤ T := (Set.uIcc_of_le hT ▸ ht).2
  have hfilter : (zerosThrough T).filter (fun ρ => ρ.im ≤ t) = zerosThrough t := by
    ext ρ
    simp only [Finset.mem_filter, mem_zerosThrough]
    constructor
    · rintro ⟨⟨hr, hr', hi, _, hz⟩, ht'⟩
      exact ⟨hr, hr', hi, ht', hz⟩
    · rintro ⟨hr, hr', hi, ht', hz⟩
      exact ⟨⟨hr, hr', hi, ht'.trans htT, hz⟩, ht'⟩
  change ((∑ ρ ∈ (zerosThrough T).filter (fun ρ => ρ.im ≤ t),
    analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - mainTerm t = countRemainder t
  rw [hfilter, countRemainder, show zeroCountUpTo t =
    ∑ ρ ∈ zerosThrough t, analyticOrderNatAt riemannZeta ρ from zeroCountUpTo_eq_sum t]
