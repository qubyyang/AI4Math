import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped Topology Interval

private theorem lowerHalfPlaneIntegral {f : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hd : DifferentiableOn ℂ f {z | z.im ≤ 0})
    (hb : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ B / (1 + ‖z‖) ^ 2) :
    Integrable (fun x : ℝ => f x) ∧ (∫ x : ℝ, f x) = 0 := by
  have hc : Continuous (fun x : ℝ => f x) :=
    hd.continuousOn.comp_continuous Complex.continuous_ofReal (fun x => by simp)
  have hi : Integrable (fun x : ℝ => f x) := by
    refine (integrable_inv_one_add_sq.const_mul B).mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    refine (hb x (by simp)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left hB (by positivity)
    nlinarith [sq_abs x, abs_nonneg x]
  refine ⟨hi, ?_⟩
  let top (r : ℝ) := ∫ x in -r..r, f x
  have ht : Tendsto top atTop (𝓝 (∫ x : ℝ, f x)) :=
    intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hbound : ∀ r : ℝ, 0 ≤ r → ‖top r‖ ≤ 4 * B / (1 + r) := by
    intro r hr
    let bottom := ∫ x : ℝ in -r..r, f (x + (-r : ℂ) * Complex.I)
    let side (x : ℝ) := ∫ y : ℝ in -r..0, f (x + y * Complex.I)
    have hrect : bottom - top r + Complex.I • side r - Complex.I • side (-r) = 0 := by
      have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        ⟨-r, -r⟩ ⟨r, 0⟩ (hd.mono (by
          intro z hz
          have hm : z.im ∈ [[-r, (0 : ℝ)]] := hz.2
          rw [uIcc_of_le (neg_nonpos.mpr hr)] at hm
          exact hm.2))
      simpa [bottom, top, side] using hh
    have hpoint (x y : ℝ) (hy : y ≤ 0) (hn : r ≤ ‖(x : ℂ) + y * Complex.I‖) :
        ‖f (x + y * Complex.I)‖ ≤ B / (1 + r) ^ 2 := by
      refine (hb _ (by simpa using hy)).trans ?_
      apply div_le_div_of_nonneg_left hB (by positivity)
      gcongr
    have hbot : ‖bottom‖ ≤ (2 * r) * (B / (1 + r) ^ 2) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x : ℝ => f (x + (-r : ℂ) * Complex.I)) (a := -r) (b := r)
        (C := B / (1 + r) ^ 2) (fun x _ => hpoint x (-r) (neg_nonpos.mpr hr) (by
          simpa [abs_of_nonneg hr] using
            Complex.abs_im_le_norm ((x : ℂ) + (-r : ℂ) * Complex.I)))
      simpa [bottom, Real.norm_eq_abs, show r - -r = 2 * r by ring,
        abs_of_nonneg hr, mul_comm] using hh
    have hs (x : ℝ) (hx : |x| = r) : ‖side x‖ ≤ r * (B / (1 + r) ^ 2) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ => f (x + y * Complex.I)) (a := -r) (b := 0)
        (C := B / (1 + r) ^ 2) (fun y hy => hpoint x y
          ((uIcc_of_le (neg_nonpos.mpr hr) ▸ uIoc_subset_uIcc hy).2) (by
            simpa [hx] using Complex.abs_re_le_norm ((x : ℂ) + y * Complex.I)))
      simpa [side, Real.norm_eq_abs, abs_of_nonneg hr, mul_comm] using hh
    have heq : top r = bottom + Complex.I • side r - Complex.I • side (-r) := by
      linear_combination -hrect
    have hmajor : ‖top r‖ ≤ 4 * r * (B / (1 + r) ^ 2) := calc
      ‖top r‖ ≤ ‖bottom‖ + ‖side r‖ + ‖side (-r)‖ := by
        rw [heq]
        simpa [norm_smul] using
          (norm_sub_le (bottom + Complex.I • side r) (Complex.I • side (-r))).trans
            (add_le_add (norm_add_le bottom (Complex.I • side r)) (le_refl _))
      _ ≤ _ := by
        have hp := hs r (abs_of_nonneg hr)
        have hm := hs (-r) (by simp [abs_of_nonneg hr])
        linarith
    refine hmajor.trans ?_
    have hdpos : 0 < 1 + r := by positivity
    simp only [← mul_div_assoc]
    rw [div_le_div_iff₀ (pow_pos hdpos _) hdpos]
    nlinarith [mul_nonneg hB (show 0 ≤ 1 + r by positivity),
      mul_nonneg hB (sq_nonneg r)]
  have htzero : Tendsto top atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hinv : Tendsto (fun r : ℝ => 4 * B / (1 + r)) atTop (𝓝 0) := by
      have hh := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id :
        Tendsto (fun r : ℝ => 1 + r) atTop atTop)
      simpa [div_eq_mul_inv] using hh.const_mul (4 * B)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono hbound) hinv
  exact tendsto_nhds_unique ht htzero

private def cauchyDen (δ : ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  (δ : ℂ) + Complex.I * (z - v)

private theorem cauchyDenLower (δ : ℝ) (z : ℂ) (v : ℝ) :
    δ - z.im ≤ ‖cauchyDen δ z v‖ := by
  simpa [cauchyDen, Complex.mul_re] using Complex.re_le_norm (cauchyDen δ z v)

private theorem cauchyDifferentiable {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z.im ≤ 0) :
    DifferentiableAt ℂ (fun w : ℂ => (∫ v : ℝ, (h v : ℂ) / cauchyDen δ w v) /
      (Real.pi : ℂ)) z := by
  let s : Set ℂ := {w | w.im < δ / 2}
  have hs : s ∈ 𝓝 z :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (show z.im < δ / 2 by linarith)
  have hl (w : ℂ) (hw : w ∈ s) (v : ℝ) : δ / 2 ≤ ‖cauchyDen δ w v‖ := by
    have hh : w.im < δ / 2 := hw
    exact (by linarith : δ / 2 ≤ δ - w.im).trans (cauchyDenLower δ w v)
  have hn (w : ℂ) (hw : w ∈ s) (v : ℝ) : cauchyDen δ w v ≠ 0 := by
    have := hl w hw v
    intro he
    rw [he, norm_zero] at this
    linarith
  have hzs : z ∈ s := mem_of_mem_nhds hs
  let F (w : ℂ) (v : ℝ) := (h v : ℂ) / cauchyDen δ w v
  let D (w : ℂ) (v : ℝ) := - (h v : ℂ) * Complex.I / cauchyDen δ w v ^ 2
  have hFm (w : ℂ) : AEStronglyMeasurable (F w) := by
    exact (show Measurable (F w) by unfold F cauchyDen; fun_prop).aestronglyMeasurable
  have hFi : Integrable (F z) := by
    refine (hi.norm.div_const (δ / 2)).mono' (hFm z) ?_
    filter_upwards with v
    rw [show F z v = (h v : ℂ) / cauchyDen δ z v by rfl, norm_div, Complex.norm_real]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hl z hzs v)
  have hDm : AEStronglyMeasurable (D z) := by
    exact (show Measurable (D z) by unfold D cauchyDen; fun_prop).aestronglyMeasurable
  have hDb : ∀ᵐ v : ℝ, ∀ w ∈ s, ‖D w v‖ ≤ ‖h v‖ / (δ / 2) ^ 2 := by
    filter_upwards with v w hw
    simp only [D, norm_div, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one, norm_pow]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    gcongr
    exact hl w hw v
  have hDd : ∀ᵐ v : ℝ, ∀ w ∈ s, HasDerivAt (F · v) (D w v) w := by
    filter_upwards with v w hw
    have hd : HasDerivAt (fun q : ℂ => cauchyDen δ q v) Complex.I w := by
      simpa [cauchyDen] using (((hasDerivAt_id w).sub_const (v : ℂ)).const_mul Complex.I).const_add
        (δ : ℂ)
    convert (hasDerivAt_const w (h v : ℂ)).div hd (hn w hw v) using 1
    simp [D, neg_mul]
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall hFm) hFi hDm hDb (hi.norm.div_const _) hDd).2.differentiableAt).div_const _

private theorem cauchyDecay {h : ℝ → ℝ} (hm : Measurable h) (hi : Integrable h)
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ v, h v ≠ 0 → |v| ≤ R)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, z.im ≤ 0 →
      ‖(∫ v : ℝ, (h v : ℂ) / cauchyDen δ z v) / (Real.pi : ℂ)‖ ≤ K / (1 + ‖z‖) := by
  let L : ℝ := 1 + (1 + R + δ) / δ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L * (∫ v : ℝ, ‖h v‖) / Real.pi, by positivity, ?_⟩
  intro z hz
  have hh (v : ℝ) : ‖(h v : ℂ) / cauchyDen δ z v‖ ≤ (L / (1 + ‖z‖)) * ‖h v‖ := by
    by_cases hv : h v = 0
    · simp [hv]
    have hn : δ ≤ ‖cauchyDen δ z v‖ :=
      (by linarith : δ ≤ δ - z.im).trans (cauchyDenLower δ z v)
    have htri : ‖z‖ ≤ ‖cauchyDen δ z v‖ + (R + δ) := by
      have he : z = -Complex.I * cauchyDen δ z v + ((v : ℂ) + Complex.I * δ) := by
        unfold cauchyDen
        linear_combination (z - (v : ℂ)) * Complex.I_sq
      calc
        ‖z‖ ≤ ‖-Complex.I * cauchyDen δ z v‖ + ‖(v : ℂ) + Complex.I * δ‖ := by
          conv_lhs => rw [he]
          exact norm_add_le _ _
        _ ≤ _ := by
          simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
          gcongr
          exact (norm_add_le _ _).trans (by
            simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ] using
              (add_le_add_right (hs v hv) δ))
    have hscale : 1 + ‖z‖ ≤ L * ‖cauchyDen δ z v‖ := by
      have hm := mul_le_mul_of_nonneg_left hn
        (show 0 ≤ (1 + R + δ) / δ by positivity)
      have he : (1 + R + δ) / δ * δ = 1 + R + δ := div_mul_cancel₀ _ hδ.ne'
      rw [he] at hm
      dsimp [L]
      nlinarith
    rw [norm_div, Complex.norm_real, div_eq_mul_inv, mul_comm ‖h v‖]
    gcongr
    rw [← one_div, div_le_div_iff₀ (hδ.trans_le hn) (by positivity), one_mul]
    exact hscale
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (∫ v : ℝ, ‖(h v : ℂ) / cauchyDen δ z v‖) / Real.pi :=
      div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) Real.pi_pos.le
    _ ≤ (∫ v : ℝ, (L / (1 + ‖z‖)) * ‖h v‖) / Real.pi := by
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      have hmeas : Measurable (fun v : ℝ => (h v : ℂ) / cauchyDen δ z v) := by
        unfold cauchyDen
        fun_prop
      have hmajor := hi.norm.const_mul (L / (1 + ‖z‖))
      exact integral_mono (hmajor.mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall hh)).norm hmajor hh
    _ = _ := by rw [integral_const_mul]; ring

theorem Conjectures.Goldbach.FixedEvenCauchyPowersCancellation : (by
  classical
  exact ∀ (h : ℝ → ℝ), Measurable h → HasCompactSupport h →
    (∀ v, 0 ≤ h v) → (∃ M : ℝ, ∀ v, h v ≤ M) →
    let P : ℝ → ℝ → ℂ := fun δ u =>
      (∫ v : ℝ, (h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))) / (Real.pi : ℂ)
    let A : ℝ → ℝ → ℂ := fun δ u => Complex.exp (-P δ u)
    ∀ δ : ℝ, 0 < δ →
    (∀ j : ℕ, 2 ≤ j → MeasureTheory.Integrable (fun u => P δ u ^ j) ∧
      (∫ u : ℝ, P δ u ^ j) = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖A δ u - 1 + P δ u‖ ≤ C * ‖P δ u‖ ^ 2)) := by
  classical
  intro h hm hc hn hb
  dsimp only
  intro δ hδ
  simp only [Complex.ofReal_sub]
  obtain ⟨M, hM⟩ := hb
  have hi : Integrable h := by
    apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport h)).1
    exact Measure.integrableOn_of_bounded hc.measure_lt_top.ne hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hn x)] using hM x)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  have hRs (v : ℝ) (hv : h v ≠ 0) : |v| ≤ max R 0 := by
    have hh := hR (subset_tsupport h hv)
    exact (by simpa [Metric.mem_closedBall, Real.dist_eq] using hh : |v| ≤ R).trans (le_max_left _ _)
  let F (z : ℂ) := (∫ v : ℝ, (h v : ℂ) / cauchyDen δ z v) / (Real.pi : ℂ)
  have hF : DifferentiableOn ℂ F {z | z.im ≤ 0} :=
    fun z hz => (cauchyDifferentiable hm hi hδ hz).differentiableWithinAt
  obtain ⟨K, hK, hdecay⟩ := cauchyDecay hm hi (le_max_right R 0) hRs hδ
  change (∀ j : ℕ, 2 ≤ j → Integrable (fun u : ℝ => F u ^ j) ∧
    (∫ u : ℝ, F u ^ j) = 0) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖Complex.exp (-F u) - 1 + F u‖ ≤ C * ‖F u‖ ^ 2)
  constructor
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine lowerHalfPlaneIntegral (f := fun z => F z ^ (2 + k)) (B := K ^ (2 + k))
      (pow_nonneg hK _) (hF.pow (2 + k)) ?_
    intro z hz
    have hp : ‖F z‖ ≤ K / (1 + ‖z‖) := hdecay z hz
    have hle : ‖F z‖ ≤ K :=
      hp.trans (div_le_self hK (le_add_of_nonneg_right (norm_nonneg z)))
    calc
      ‖F z ^ (2 + k)‖ = ‖F z‖ ^ 2 * ‖F z‖ ^ k := by rw [norm_pow, pow_add]
      _ ≤ (K / (1 + ‖z‖)) ^ 2 * K ^ k :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp _)
          (pow_le_pow_left₀ (norm_nonneg _) hle _) (pow_nonneg (norm_nonneg _) _)
          (sq_nonneg _)
      _ = _ := by rw [pow_add K, div_pow]; ring
  · refine ⟨Real.exp K, (Real.exp_pos _).le, fun u => ?_⟩
    have hu : ‖F (u : ℂ)‖ ≤ K / (1 + ‖(u : ℂ)‖) := hdecay u (by simp)
    have hk : ‖F (u : ℂ)‖ ≤ K :=
      hu.trans (div_le_self hK (le_add_of_nonneg_right (norm_nonneg _)))
    calc
      _ ≤ ‖F u‖ ^ 2 * Real.exp ‖F u‖ := by
        simpa [Finset.sum_range_succ, sub_neg_eq_add, sub_add_eq_sub_sub, norm_neg] using
          Complex.norm_exp_sub_sum_le_norm_mul_exp (-F u) 2
      _ ≤ _ :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (sq_nonneg _)).trans_eq (mul_comm _ _)
