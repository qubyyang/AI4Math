import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Complex Set MeasureTheory Filter
open scoped Topology

private noncomputable def vert (x y : ℝ) : ℂ := (x : ℂ) + Complex.I * y

private lemma vert_re (x y : ℝ) : (vert x y).re = x := by
  simp [vert, Complex.mul_re]

private lemma vert_im (x y : ℝ) : (vert x y).im = y := by
  simp [vert, Complex.mul_im]

private lemma continuous_vert (x : ℝ) : Continuous (vert x) := by
  unfold vert
  fun_prop

private lemma vert_integrable {f : ℂ → ℂ} {x B : ℝ}
    (hc : Continuous (fun y => f (vert x y)))
    (hb : ∀ y : ℝ, ‖f (vert x y)‖ ≤ B / (1 + y ^ 2)) :
    Integrable (fun y => f (vert x y)) :=
  (integrable_inv_one_add_sq.const_mul B).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun y => by simpa [div_eq_mul_inv] using hb y)

private lemma shift_line {f : ℂ → ℂ} {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f {w | a ≤ w.re ∧ w.re ≤ b})
    (ha : Integrable (fun y => f (vert a y)))
    (hb : Integrable (fun y => f (vert b y)))
    (hd : ∀ x ∈ Icc a b, ∀ y : ℝ, 1 ≤ |y| →
      ‖f (vert x y)‖ ≤ B / (1 + y ^ 2)) :
    (∫ y, f (vert b y)) = ∫ y, f (vert a y) := by
  let T (n : ℕ) : ℝ := (n : ℝ) + 1
  let D (n : ℕ) : ℂ := ∫ x : ℝ in a..b, f (vert x (-T n))
  let U (n : ℕ) : ℂ := ∫ x : ℝ in a..b, f (vert x (T n))
  let L (n : ℕ) : ℂ := ∫ y : ℝ in -T n..T n, f (vert a y)
  let R (n : ℕ) : ℂ := ∫ y : ℝ in -T n..T n, f (vert b y)
  have hT (n : ℕ) : 1 ≤ T n := by dsimp [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have htn : Tendsto (fun n => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp ht
  have hL : Tendsto L atTop (𝓝 (∫ y, f (vert a y))) :=
    intervalIntegral_tendsto_integral ha htn ht
  have hR : Tendsto R atTop (𝓝 (∫ y, f (vert b y))) :=
    intervalIntegral_tendsto_integral hb htn ht
  have hrect (n : ℕ) : D n - U n + Complex.I * R n - Complex.I * L n = 0 := by
    have hh : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc (-T n) (T n)) := by
      apply hf.mono
      intro w hw
      have hwre := (mem_reProdIm.mp hw).1
      rw [uIcc_of_le hab] at hwre
      exact hwre
    simpa only [D, U, R, L, vert, smul_eq_mul, mul_comm Complex.I] using
      integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T n⟩ ⟨b, T n⟩ hh
  have hside (n : ℕ) (y : ℝ) (hy : |y| = T n) :
      ‖∫ x : ℝ in a..b, f (vert x y)‖ ≤ B * (b - a) / T n := by
    have ht0 : 0 < T n := lt_of_lt_of_le zero_lt_one (hT n)
    have hconst : ∀ x ∈ uIoc a b, ‖f (vert x y)‖ ≤ B / (1 + T n ^ 2) := by
      intro x hx
      rw [uIoc_of_le hab] at hx
      have hh := hd x ⟨hx.1.le, hx.2⟩ y (hy ▸ hT n)
      rwa [← sq_abs y, hy] at hh
    have he := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    rw [abs_of_nonneg (sub_nonneg.mpr hab), div_mul_eq_mul_div] at he
    exact he.trans (div_le_div_of_nonneg_left (mul_nonneg hB (sub_nonneg.mpr hab)) ht0
      (by nlinarith only [hT n, sq_nonneg (T n - 1)]))
  have hbound : Tendsto (fun n : ℕ => B * (b - a) / T n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ht).const_mul (B * (b - a))
  have hD : Tendsto D atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hside n (-T n)
      (by rw [abs_neg, abs_of_nonneg (zero_le_one.trans (hT n))])) hbound
  have hU : Tendsto U atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hside n (T n)
      (abs_of_nonneg (zero_le_one.trans (hT n)))) hbound
  have hlim := ((hD.sub hU).add (hR.const_mul Complex.I)).sub (hL.const_mul Complex.I)
  have he := tendsto_nhds_unique hlim
    (show Tendsto (fun n : ℕ => D n - U n + Complex.I * R n - Complex.I * L n) atTop (𝓝 0) by
      simp only [hrect]; exact tendsto_const_nhds)
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [sub_zero, zero_add, sub_eq_zero] using he

private lemma vert_sub_re_bound (x y c : ℝ) : |x - c| ≤ ‖vert x y - (c : ℂ)‖ := by
  simpa only [Complex.sub_re, vert_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm (vert x y - (c : ℂ))

private lemma vert_sub_im_bound (x y c : ℝ) : |y| ≤ ‖vert x y - (c : ℂ)‖ := by
  simpa only [Complex.sub_im, vert_im, Complex.ofReal_im, sub_zero] using
    Complex.abs_im_le_norm (vert x y - (c : ℂ))

private noncomputable def poleModel (w : ℂ) : ℂ := (w - 1)⁻¹ - (w - (-1 : ℂ))⁻¹

private lemma poleModel_bound {x y d e : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (hde : d ≤ ‖vert x y - (1 : ℂ)‖) (hee : e ≤ ‖vert x y - (-1 : ℂ)‖) :
    ‖poleModel (vert x y)‖ ≤ (2 * (1 + (d * e)⁻¹)) / (1 + y ^ 2) := by
  let w := vert x y
  have h1 : w - 1 ≠ 0 := norm_pos_iff.mp (hd.trans_le hde)
  have h2 : w - (-1 : ℂ) ≠ 0 := norm_pos_iff.mp (he.trans_le hee)
  have hf : poleModel w = 2 / ((w - 1) * (w - (-1 : ℂ))) := by
    unfold poleModel
    field_simp
    ring
  have hp : 0 < ‖w - 1‖ * ‖w - (-1 : ℂ)‖ :=
    mul_pos (hd.trans_le hde) (he.trans_le hee)
  have hy : y ^ 2 ≤ ‖w - 1‖ * ‖w - (-1 : ℂ)‖ := by
    rw [← sq_abs y, pow_two]
    apply mul_le_mul
    · simpa using vert_sub_im_bound x y 1
    · simpa using vert_sub_im_bound x y (-1)
    · exact abs_nonneg y
    · exact norm_nonneg _
  have ho : 1 ≤ (d * e)⁻¹ * (‖w - 1‖ * ‖w - (-1 : ℂ)‖) := by
    rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hd he), one_mul]
    exact mul_le_mul hde hee he.le (norm_nonneg _)
  change ‖poleModel w‖ ≤ _
  rw [hf, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  nlinarith only [hy, ho]

private lemma poleModel_integrable {x : ℝ} (h1 : x ≠ 1) (h2 : x ≠ -1) :
    Integrable (fun y => poleModel (vert x y)) := by
  have hne (c : ℝ) (hc : x ≠ c) (y : ℝ) : vert x y - (c : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((abs_pos.mpr (sub_ne_zero.mpr hc)).trans_le (vert_sub_re_bound x y c))
  refine vert_integrable (B := 2 * (1 + (|x - 1| * |x - (-1)|)⁻¹)) ?_ fun y => ?_
  · unfold poleModel
    have hc (c : ℝ) : Continuous (fun y => vert x y - (c : ℂ)) :=
      (continuous_vert x).sub continuous_const
    exact ((hc 1).inv₀ (by simpa using hne 1 h1)).sub
      ((hc (-1)).inv₀ (by simpa using hne (-1) h2))
  · exact poleModel_bound (abs_pos.mpr (sub_ne_zero.mpr h1))
      (abs_pos.mpr (sub_ne_zero.mpr h2)) (by simpa using vert_sub_re_bound x y 1)
      (by simpa using vert_sub_re_bound x y (-1))

private lemma cauchy_density {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun y : ℝ => a / (a ^ 2 + y ^ 2)) ∧
      (∫ y : ℝ, a / (a ^ 2 + y ^ 2)) = Real.pi * (a / |a|) := by
  have he (y : ℝ) : a / (a ^ 2 + y ^ 2) = a⁻¹ * (1 + (a⁻¹ * y) ^ 2)⁻¹ := by
    have hp : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hq : 1 + (a⁻¹ * y) ^ 2 ≠ 0 := by positivity
    field_simp [ha, hp, hq]
  simp_rw [he]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero ha)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_inv, div_inv_eq_mul]
  have habs : |a| ≠ 0 := abs_ne_zero.mpr ha
  field_simp
  nlinarith [sq_abs a]

private lemma poleModel_integral {x : ℝ} (h1 : x ≠ 1) (h2 : -1 < x) :
    (∫ y, poleModel (vert x y)) = ((Real.pi * ((x - 1) / |x - 1|) - Real.pi : ℝ) : ℂ) := by
  have hi := poleModel_integrable h1 h2.ne'
  have hre (c y : ℝ) :
      ((vert x y - (c : ℂ))⁻¹).re = (x - c) / ((x - c)^2 + y^2) := by
    simp [Complex.inv_re, Complex.normSq_apply, vert_re, vert_im, pow_two]
  have him (c y : ℝ) :
      ((vert x y - (c : ℂ))⁻¹).im = -y / ((x - c)^2 + y^2) := by
    simp [Complex.inv_im, Complex.normSq_apply, vert_re, vert_im, pow_two]
  have hr1 := cauchy_density (sub_ne_zero.mpr h1)
  have hr2 := cauchy_density (sub_ne_zero.mpr h2.ne')
  apply Complex.ext
  · rw [Complex.ofReal_re]
    change RCLike.re (∫ y, poleModel (vert x y)) = _
    rw [← integral_re hi]
    simp only [RCLike.re_eq_complex_re, poleModel, Complex.sub_re]
    have hl (y : ℝ) := hre 1 y
    have hk (y : ℝ) := hre (-1) y
    push_cast at hl hk
    simp_rw [hl, hk]
    rw [integral_sub hr1.1 hr2.1, hr1.2, hr2.2,
      abs_of_pos (sub_pos.mpr h2), div_self (sub_ne_zero.mpr h2.ne'), mul_one]
  · rw [Complex.ofReal_im]
    change RCLike.im (∫ y, poleModel (vert x y)) = 0
    rw [← integral_im hi]
    let g (y : ℝ) := (poleModel (vert x y)).im
    change (∫ y, g y) = 0
    have ho (y : ℝ) : g (-y) = -g y := by
      have hl (t : ℝ) := him 1 t
      have hk (t : ℝ) := him (-1) t
      push_cast at hl hk
      simp only [g, poleModel, Complex.sub_im, hl, hk, neg_neg, neg_sq, neg_div]
      ring
    have hsym := integral_neg_eq_self g volume
    simp_rw [ho] at hsym
    rw [integral_neg] at hsym
    linarith

private lemma norm_exp_real_mul (w : ℂ) (t : ℝ) :
    ‖Complex.exp (w * t)‖ = Real.exp (w.re * t) := by
  simp [Complex.norm_exp, Complex.mul_re]

private lemma norm_exp_neg_log (w : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖Complex.exp (-w * Real.log x)‖ = (x ^ w.re)⁻¹ := by
  rw [norm_exp_real_mul, Complex.neg_re, neg_mul, Real.exp_neg,
    Real.rpow_def_of_pos hx, mul_comm]

private lemma norm_integral_decay {f : ℝ → ℂ} {B : ℝ} (hf : Integrable f)
    (hb : ∀ y, ‖f y‖ ≤ B / (1 + y ^ 2)) :
    ‖∫ y, f y‖ ≤ B * Real.pi := by
  apply (norm_integral_le_integral_norm f).trans
  calc
    _ ≤ ∫ y : ℝ, B * (1 + y ^ 2)⁻¹ :=
      integral_mono hf.norm (integrable_inv_one_add_sq.const_mul B)
        (fun y => by simpa [div_eq_mul_inv] using hb y)
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem Conjectures.Goldbach.FixedEvenRatiosModelHalfResidue : (by
  classical
  exact ∀ (N τ H C ε : ℝ) (Q J S : ℂ → ℂ) (b : ℕ → ℝ)
    (err : ℝ → ℂ), 16 ≤ Real.log N → 0 < N → 0 ≤ τ → τ ≤ (Real.log N)^2 →
    0 ≤ C → 0 ≤ H →
    let α := 2 / Real.log N
    let z := fun σ u : ℝ => (σ : ℂ) + Complex.I * u
    let exp := Complex.exp
    let V := fun w : ℂ => (1 - exp (-w * Real.log 2)) * exp (((α : ℂ) - w) * τ)
    let I := fun (f : ℂ → ℂ) (σ : ℝ) =>
      (∫ u : ℝ, V (z σ u) * f (z σ u)) / (2 * Real.pi : ℂ)
    let strip := fun a : ℝ => {w : ℂ | a ≤ w.re ∧ w.re ≤ 1.02}
    (∀ w ∈ strip α, DifferentiableAt ℂ Q w ∧ ‖Q w‖ ≤ H / (1 + w.im^2)) →
    (∀ w ∈ strip (1/4), DifferentiableAt ℂ J w ∧ ‖J w‖ ≤ C / (1 + w.im^2)) →
    J 1 = 1 →
    MeasureTheory.Integrable (fun u => S (z 1.02 u)) →
    Summable (fun j : ℕ => |b j| / Real.rpow ((j : ℝ)+1) 1.02) →
    (∀ u : ℝ, let w := z 1.02 u
      Q w + exp ((w-1) * Real.log N) * J w / (w-1) =
        S w * ∑' j : ℕ, (b j : ℂ) * exp (-w * Real.log ((j : ℝ)+1))) →
    MeasureTheory.Integrable err → (∫ u, ‖err u‖) ≤ ε →
    let F := fun x : ℝ =>
      (∫ u : ℝ, S (z 1.02 u) * exp (-z 1.02 u * Real.log x)) / (2 * Real.pi : ℂ)
    let p := fun j : ℕ =>
      let x := Real.exp τ * ((j : ℝ)+1)
      (b j : ℂ) * (F x - F (2*x))
    let M := I Q α + ∫ u : ℝ, exp (-Complex.I * u * τ) * err u
    Summable p ∧
    ‖M - ((Real.exp (α*τ) : ℂ) * (∑' j, p j) - (Real.exp ((α-1)*τ) : ℂ) / 2)‖ ≤
      ε + 4*C*Real.rpow N (-0.75)*Real.exp (-(1/4-α)*τ)) := by
  classical
  intro N τ H C ε Q J S b err hlog hN hτ hτmax hC hH α z exp V I strip hQ hJ hJone hS hb hcompletion herr herrbound F p M
  have hz : z = vert := funext fun _ => funext fun _ => rfl
  have hα0 : 0 < α := div_pos (by norm_num) (by linarith)
  have hα : α ≤ 1/4 := by
    change 2 / Real.log N ≤ _
    apply (div_le_iff₀ (by linarith : 0 < Real.log N)).mpr
    linarith
  have hαr : α ≤ 1.02 := hα.trans (by norm_num)
  have hVd : Differentiable ℂ V := by
    dsimp only [V, exp]
    fun_prop
  have hVnorm (w : ℂ) (hw : 0 ≤ w.re) :
      ‖V w‖ ≤ 2 * Real.exp ((α - w.re) * τ) := by
    change ‖(1 - Complex.exp (-w * Real.log 2)) *
      Complex.exp (((α : ℂ) - w) * τ)‖ ≤ _
    rw [norm_mul, norm_exp_real_mul, Complex.sub_re, Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_exp_real_mul, Complex.neg_re]
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw)
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    linarith
  have hVtwo (w : ℂ) (hw : α ≤ w.re) : ‖V w‖ ≤ 2 := by
    apply (hVnorm w (hα0.le.trans hw)).trans
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) hτ)
    linarith
  let q (w : ℂ) := V w * Q w
  have hqd : DifferentiableOn ℂ q {w | α ≤ w.re ∧ w.re ≤ 1.02} :=
    fun w hw => ((hVd w).mul (hQ w hw).1).differentiableWithinAt
  have hqb (x : ℝ) (hx : x ∈ Icc α 1.02) (y : ℝ) :
      ‖q (vert x y)‖ ≤ (2 * H) / (1 + y ^ 2) := by
    have hw : vert x y ∈ strip α := by simpa [strip, vert_re] using hx
    have h1 := (hQ _ hw).2
    rw [vert_im] at h1
    change ‖V (vert x y) * Q (vert x y)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ 2 * (H / (1 + y ^ 2)) := mul_le_mul
        (hVtwo _ (by simpa [vert_re] using hx.1)) h1 (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hqi (x : ℝ) (hx : x ∈ Icc α 1.02) : Integrable (fun y => q (vert x y)) := by
    apply vert_integrable _ (hqb x hx)
    apply continuousOn_univ.mp
    exact hqd.continuousOn.comp (continuous_vert x).continuousOn
      (fun y _ => by
        change α ≤ (vert x y).re ∧ (vert x y).re ≤ 1.02
        rwa [vert_re])
  have hQshift : (∫ y, q (vert 1.02 y)) = ∫ y, q (vert α y) :=
    shift_line hαr (by positivity) hqd (hqi α ⟨le_rfl, hαr⟩)
      (hqi 1.02 ⟨hαr, le_rfl⟩) (fun x hx y _ => hqb x hx y)
  let A (w : ℂ) := V w * (Complex.exp ((w - 1) * Real.log N) * J w)
  let f (w : ℂ) := A w / (w - 1)
  let r : ℂ := A 1
  have hAd : DifferentiableOn ℂ A (strip (1/4)) := by
    have he : Differentiable ℂ (fun w : ℂ => Complex.exp ((w - 1) * Real.log N)) := by fun_prop
    exact fun w hw => ((hVd w).mul ((he w).mul (hJ w hw).1)).differentiableWithinAt
  have hr : r = (Real.exp ((α-1)*τ) : ℂ) / 2 := by
    have htwo : Complex.exp (-(1 : ℂ) * Real.log 2) = (2 : ℂ)⁻¹ := by
      rw [neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
      norm_num
    have he : Complex.exp (((α : ℂ) - 1) * τ) = (Real.exp ((α - 1) * τ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    simp only [r, A, V, exp, sub_self, zero_mul, Complex.exp_zero, hJone, mul_one, htwo, he]
    ring
  have hAb (x : ℝ) (hx : x ∈ Icc (1/4 : ℝ) 1.02) (y : ℝ) :
      ‖A (vert x y)‖ ≤
        (2 * Real.exp ((x - 1) * Real.log N) * C * Real.exp ((α-x)*τ)) / (1 + y^2) := by
    have hw : vert x y ∈ strip (1/4) := by simpa [strip, vert_re] using hx
    have hJb := (hJ _ hw).2
    rw [vert_im] at hJb
    have hv := hVnorm (vert x y) (by rw [vert_re]; linarith [hx.1])
    rw [vert_re] at hv
    dsimp only [A]
    simp only [norm_mul, norm_exp_real_mul, Complex.sub_re, Complex.one_re, vert_re]
    calc
      _ ≤ (2 * Real.exp ((α-x)*τ)) *
          (Real.exp ((x - 1) * Real.log N) * (C / (1 + y^2))) :=
        mul_le_mul hv (mul_le_mul_of_nonneg_left hJb (Real.exp_nonneg _))
          (by positivity) (by positivity)
      _ = _ := by ring
  let B := 2 * Real.exp ((1.02 - 1) * Real.log N) * C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAb_uniform (x : ℝ) (hx : x ∈ Icc (1/4 : ℝ) 1.02) (y : ℝ) :
      ‖A (vert x y)‖ ≤ B / (1 + y^2) := by
    apply (hAb x hx y).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 1) (by linarith : 0 ≤ Real.log N))
    have ht : Real.exp ((α-x)*τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hα.trans hx.1)) hτ)
    dsimp [B]
    calc
      _ ≤ (2 * Real.exp ((1.02 - 1) * Real.log N) * C) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hC) ht (Real.exp_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hfb (x : ℝ) {y d : ℝ} (hd : 0 < d) (hn : d ≤ ‖vert x y - 1‖)
      {K : ℝ} (hK : 0 ≤ K) (hA : ‖A (vert x y)‖ ≤ K / (1 + y^2)) :
      ‖f (vert x y)‖ ≤ (K / d) / (1 + y^2) := by
    change ‖A (vert x y) / (vert x y - 1)‖ ≤ _
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hd hn).trans
      ((div_le_div_of_nonneg_right hA hd.le).trans_eq (by ring))
  have hfi (x : ℝ) (hx : x ∈ Icc (1/4 : ℝ) 1.02) (hx1 : x ≠ 1) :
      Integrable (fun y => f (vert x y)) := by
    have hn (y : ℝ) : |x - 1| ≤ ‖vert x y - 1‖ := by simpa using vert_sub_re_bound x y 1
    have hd : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hx1)
    refine vert_integrable (B := B / |x - 1|) ?_ (fun y =>
      hfb x hd (hn y) hB (hAb_uniform x hx y))
    have hc := hAd.continuousOn.comp (continuous_vert x).continuousOn
      (s := univ) (fun y _ => by
        change (1/4 : ℝ) ≤ (vert x y).re ∧ (vert x y).re ≤ 1.02
        rwa [vert_re])
    exact (continuousOn_univ.mp hc).div ((continuous_vert x).sub continuous_const)
      (fun y => norm_pos_iff.mp (hd.trans_le (hn y)))
  let g (w : ℂ) := dslope A 1 w + r / (w - (-1 : ℂ))
  have hneighborhood : strip (1/4) ∈ 𝓝 (1 : ℂ) := by
    have hopen : IsOpen {w : ℂ | (1/4 : ℝ) < w.re ∧ w.re < 1.02} := by
      change IsOpen ({w : ℂ | (1/4 : ℝ) < w.re} ∩ {w : ℂ | w.re < 1.02})
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    exact Filter.mem_of_superset (hopen.mem_nhds (by norm_num)) (fun w (hw :
      (1/4 : ℝ) < w.re ∧ w.re < 1.02) => ⟨hw.1.le, hw.2.le⟩)
  have hgd : DifferentiableOn ℂ g (strip (1/4)) := by
    refine ((Complex.differentiableOn_dslope hneighborhood).mpr hAd).add ?_
    intro w hw
    have hn : w - (-1 : ℂ) ≠ 0 := by
      intro hn
      have hh : (1/4 : ℝ) ≤ w.re := hw.1
      have he := congrArg Complex.re (sub_eq_zero.mp hn)
      norm_num at he
      linarith
    exact ((differentiableAt_const r).div (differentiableAt_id.sub (differentiableAt_const _))
      hn).differentiableWithinAt
  have hdecomp (w : ℂ) (hw : w ≠ 1) (hw' : w ≠ -1) : g w = f w - r * poleModel w := by
    unfold g f poleModel
    rw [dslope_of_ne A hw, slope_def_field]
    change (A w - r) / (w - 1) + r / (w - (-1 : ℂ)) = _
    field_simp [sub_ne_zero.mpr hw, sub_ne_zero.mpr hw']
    ring
  have hxl : (1/4 : ℝ) ∈ Icc (1/4 : ℝ) 1.02 := ⟨le_rfl, by norm_num⟩
  have hxr : (1.02 : ℝ) ∈ Icc (1/4 : ℝ) 1.02 := ⟨by norm_num, le_rfl⟩
  have hleft := hfi (1/4) hxl (by norm_num)
  have hright := hfi 1.02 hxr (by norm_num)
  have hmodelL := poleModel_integrable (x := 1/4) (by norm_num) (by norm_num)
  have hmodelR := poleModel_integrable (x := 1.02) (by norm_num) (by norm_num)
  have hdecomp_vert (x : ℝ) (hx1 : x ≠ 1) (hx2 : x ≠ -1) (y : ℝ) :
      g (vert x y) = f (vert x y) - r * poleModel (vert x y) := by
    apply hdecomp
    · intro h
      apply hx1
      simpa [vert_re] using congrArg Complex.re h
    · intro h
      apply hx2
      simpa [vert_re] using congrArg Complex.re h
  have hgL (y : ℝ) := hdecomp_vert (1/4) (by norm_num) (by norm_num) y
  have hgR (y : ℝ) := hdecomp_vert 1.02 (by norm_num) (by norm_num) y
  have hgLi : Integrable (fun y => g (vert (1/4) y)) :=
    (hleft.sub (hmodelL.const_mul r)).congr (Eventually.of_forall fun y => (hgL y).symm)
  have hgRi : Integrable (fun y => g (vert 1.02 y)) :=
    (hright.sub (hmodelR.const_mul r)).congr (Eventually.of_forall fun y => (hgR y).symm)
  have hGshift :=
    shift_line (B := B + ‖r‖ * 4) (by norm_num : (1/4 : ℝ) ≤ 1.02)
      (by positivity) hgd hgLi hgRi (by
        intro x hx y hy
        have hn1 : 1 ≤ ‖vert x y - 1‖ := hy.trans (by simpa using vert_sub_im_bound x y 1)
        have hn2 : 1 ≤ ‖vert x y - (-1 : ℂ)‖ :=
          hy.trans (by simpa using vert_sub_im_bound x y (-1))
        rw [hdecomp _ (sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le hn1)))
          (sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans_le hn2)))]
        apply (norm_sub_le _ _).trans
        rw [norm_mul]
        have h1 := hfb x zero_lt_one hn1 hB (hAb_uniform x hx y)
        have h2 := poleModel_bound zero_lt_one zero_lt_one hn1 hn2
        norm_num at h1 h2
        calc
          _ ≤ B / (1 + y ^ 2) + ‖r‖ * (4 / (1 + y ^ 2)) :=
            (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
          _ = _ := by ring)
  simp_rw [hgL, hgR] at hGshift
  rw [integral_sub hright (hmodelR.const_mul _), integral_sub hleft (hmodelL.const_mul _),
    integral_const_mul, integral_const_mul, poleModel_integral (x := 1.02) (by norm_num) (by norm_num),
    poleModel_integral (x := 1/4) (by norm_num) (by norm_num)] at hGshift
  have hfshift : (∫ y, f (vert 1.02 y)) =
      (∫ y, f (vert (1/4) y)) + (2 * Real.pi : ℂ) * r := by
    have hl : ((1/4 : ℝ) - 1) / |(1/4 : ℝ) - 1| = -1 := by norm_num
    have hu : ((1.02 : ℝ) - 1) / |(1.02 : ℝ) - 1| = 1 := by norm_num
    rw [hl, hu] at hGshift
    push_cast at hGshift
    linear_combination hGshift
  have hNpow : Real.exp (((1/4 : ℝ) - 1) * Real.log N) = Real.rpow N (-0.75) := by
    change _ = N ^ (-0.75 : ℝ)
    rw [Real.rpow_def_of_pos hN, mul_comm]
    norm_num
  have hfleft : ‖(∫ y, f (vert (1/4) y)) / (2 * Real.pi : ℂ)‖ ≤
      4*C*Real.rpow N (-0.75)*Real.exp (-(1/4-α)*τ) := by
    let K := 2 * Real.rpow N (-0.75) * C * Real.exp ((α-1/4)*τ)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hnorm := norm_integral_decay hleft (B := K / (3/4)) (fun y => by
      have hn : (3/4 : ℝ) ≤ ‖vert (1/4) y - 1‖ := by
        have ht := vert_sub_re_bound (1/4) y 1
        norm_num at ht ⊢
        exact ht
      apply hfb (1/4) (by norm_num) hn hK
      simpa only [hNpow, K] using hAb (1/4) hxl y)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    apply hnorm.trans
    rw [show -(1/4-α) = α-1/4 by ring]
    dsimp [K]
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hC
      (Real.rpow_nonneg hN.le (-0.75))) (Real.exp_nonneg ((α-1/4)*τ))) Real.pi_pos.le]

  let d (j : ℕ) (y : ℝ) := (b j : ℂ) * Complex.exp (-z 1.02 y * Real.log ((j : ℝ)+1))
  let v (y : ℝ) := V (z 1.02 y) * S (z 1.02 y)
  let W (j : ℕ) := |b j| / (((j : ℝ)+1) ^ (1.02 : ℝ))
  let G (j : ℕ) (y : ℝ) := v y * d j y
  have hd_norm (j : ℕ) (y : ℝ) : ‖d j y‖ = W j := by
    dsimp only [d, W]
    rw [norm_mul, norm_exp_neg_log _ (by positivity), hz, vert_re, Complex.norm_real,
      Real.norm_eq_abs, ← div_eq_mul_inv]
  have hG_norm (j : ℕ) (y : ℝ) : ‖G j y‖ ≤ (2 * W j) * ‖S (z 1.02 y)‖ := by
    have hv := hVtwo (z 1.02 y) (by simpa [hz, vert_re] using hαr)
    rw [show ‖G j y‖ = ‖V (z 1.02 y)‖ * ‖S (z 1.02 y)‖ * W j by
      simp only [G, v, norm_mul, hd_norm]]
    calc
      _ ≤ 2 * ‖S (z 1.02 y)‖ * W j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
          (by dsimp [W]; positivity)
      _ = _ := by ring
  have hGi (j : ℕ) : Integrable (G j) := by
    have hdcont : Continuous (d j) := by
      dsimp only [d]
      rw [hz]
      have := continuous_vert 1.02
      fun_prop
    have hVcont : Continuous (fun y => V (z 1.02 y)) := by
      rw [hz]
      exact hVd.continuous.comp (continuous_vert 1.02)
    exact (hS.norm.const_mul (2 * W j)).mono'
      ((hVcont.aestronglyMeasurable.mul hS.aestronglyMeasurable).mul hdcont.aestronglyMeasurable)
      (Eventually.of_forall (hG_norm j))
  have hGsum : Summable (fun j => ∫ y, ‖G j y‖) := by
    have hb' : Summable W := hb
    refine ((hb'.mul_left 2).mul_right (∫ y, ‖S (z 1.02 y)‖)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
    rw [← integral_const_mul]
    exact integral_mono (hGi j).norm (hS.norm.const_mul (2 * W j)) (hG_norm j)
  let E : ℂ := (Real.exp (α*τ) : ℂ)
  let P : ℂ := 2 * Real.pi
  have hE : E ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hP : P ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  let k (x : ℝ) (y : ℝ) := S (z 1.02 y) * Complex.exp (-z 1.02 y * Real.log x)
  have hki {x : ℝ} (hx : 0 < x) : Integrable (k x) := by
    have hc : Continuous (fun y => Complex.exp (-z 1.02 y * Real.log x)) := by
      rw [hz]
      have := continuous_vert 1.02
      fun_prop
    refine (hS.norm.const_mul ((x ^ (1.02 : ℝ))⁻¹)).mono'
      (hS.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    change ‖S (z 1.02 y) * Complex.exp (-z 1.02 y * Real.log x)‖ ≤ _
    rw [norm_mul, norm_exp_neg_log _ hx, hz, vert_re, mul_comm]
  have hterm (j : ℕ) : (∫ y, G j y) = E * p j * P := by
    let x := Real.exp τ * ((j : ℝ)+1)
    have hj : 0 < (j : ℝ)+1 := by positivity
    have hx : 0 < x := mul_pos (Real.exp_pos _) hj
    have hx2 : 0 < 2*x := by positivity
    have hlogx : Real.log x = τ + Real.log ((j : ℝ)+1) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hj.ne', Real.log_exp]
    have hlog2x : Real.log (2*x) = Real.log 2 + (τ + Real.log ((j : ℝ)+1)) := by
      rw [Real.log_mul (by norm_num) hx.ne', hlogx]
    have he (y : ℝ) : G j y = (E * (b j : ℂ)) * (k x y - k (2*x) y) := by
      let w := z 1.02 y
      change ((1 - Complex.exp (-w * Real.log 2)) *
        Complex.exp (((α : ℂ)-w)*τ) * S w) *
          ((b j : ℂ) * Complex.exp (-w * Real.log ((j : ℝ)+1))) = _
      change _ = (E * (b j : ℂ)) * (S w * Complex.exp (-w * Real.log x) -
        S w * Complex.exp (-w * Real.log (2*x)))
      rw [hlog2x, hlogx]
      push_cast
      rw [show ((α : ℂ)-w)*τ = (α*τ : ℂ) + -w*τ by ring,
        Complex.exp_add, show Complex.exp ((α : ℂ)*τ) = E by
          simp [E, Complex.ofReal_exp]]
      simp only [mul_add, Complex.exp_add]
      ring
    simp_rw [he]
    rw [integral_const_mul, integral_sub (hki hx) (hki hx2)]
    change _ = E * ((b j : ℂ) * ((∫ y, k x y) / P - (∫ y, k (2*x) y) / P)) * P
    field_simp
  have hcomp (y : ℝ) : (∑' j, G j y) = q (vert 1.02 y) + f (vert 1.02 y) := by
    have hdsum : Summable (fun j => d j y) :=
      Summable.of_norm (by simpa only [hd_norm] using (show Summable W from hb))
    have he := (hdsum.hasSum.mul_left (v y)).tsum_eq
    change (∑' j, G j y) = _ at he
    rw [he]
    have hc := congrArg (fun t : ℂ => V (z 1.02 y) * t) (hcompletion y)
    change V (z 1.02 y) * (Q (z 1.02 y) +
      Complex.exp ((z 1.02 y - 1) * Real.log N) * J (z 1.02 y) / (z 1.02 y - 1)) =
      V (z 1.02 y) * (S (z 1.02 y) * ∑' j, d j y) at hc
    rw [← mul_assoc] at hc
    change V (z 1.02 y) * S (z 1.02 y) * (∑' j, d j y) = _
    rw [← hc, hz]
    simp only [q, f, A, mul_add, mul_div_assoc]
  have hsum := hasSum_integral_of_summable_integral_norm hGi hGsum
  have hsum' : HasSum p ((∫ y, ∑' j, G j y) / (E * P)) := by
    refine (hsum.div_const (E * P)).congr_fun fun j => ?_
    change p j = (∫ y, G j y) / (E * P)
    rw [hterm]
    field_simp
  refine ⟨hsum'.summable, ?_⟩
  have hseries : E * (∑' j, p j) =
      (∫ y, q (vert α y)) / P + (∫ y, f (vert (1/4) y)) / P + r := by
    rw [hsum'.tsum_eq]
    simp_rw [hcomp]
    rw [integral_add (hqi 1.02 ⟨hαr, le_rfl⟩) hright, hQshift, hfshift]
    change E * ((_ + (_ + P * r)) / (E * P)) = _
    field_simp
    ring
  let e := ∫ y : ℝ, Complex.exp (-Complex.I * y * τ) * err y
  have he : ‖e‖ ≤ ε := by
    apply (norm_integral_le_integral_norm _).trans
    have hphase (y : ℝ) : ‖Complex.exp (-Complex.I * y * τ)‖ = 1 := by
      rw [norm_exp_real_mul]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero]
    simpa only [norm_mul, hphase, one_mul] using herrbound
  change ‖I Q α + e - (E * (∑' j, p j) - (Real.exp ((α-1)*τ) : ℂ) / 2)‖ ≤ _
  rw [hseries, ← hr]
  have hI : I Q α = (∫ y, q (vert α y)) / P := by
    dsimp only [I, q, P]
    rw [hz]
  rw [hI]
  convert (norm_sub_le e ((∫ y, f (vert (1/4) y)) / P)).trans
    (add_le_add he hfleft) using 1
  congr 1
  ring
