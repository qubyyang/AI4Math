import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter Function
open scoped FourierTransform SchwartzMap ENNReal Topology

-- The angular frequency corresponding to the Fourier variable w is 2πw.
private lemma fixed_fourier (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ t, f t * Complex.exp (-Complex.I * ((2 * Real.pi * w * t : ℝ) : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

private lemma fixed_pairing (f : ℝ → ℂ) (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x • 𝓕 f x) = ∫ x, 𝓕 g x • f x := by
  simp only [SchwartzMap.fourier_coe]
  have he := (VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure ℝ)) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable hf).symm
  rw [flip_innerₗ] at he
  exact he

private lemma fixed_inv_pairing (f : ℝ → ℂ) (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x • 𝓕⁻ f x) = ∫ x, 𝓕⁻ g x • f x := by
  let L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := -(innerₗ ℝ)
  have hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by
    simpa [L] using (continuous_inner (𝕜 := ℝ) (E := ℝ)).neg
  have hflip : L.flip = L := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm x y]
  simp only [SchwartzMap.fourierInv_coe]
  have he := (VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure ℝ)) (L := L) Real.continuous_fourierChar hL g.integrable hf).symm
  rw [hflip] at he
  exact he

private lemma fixed_ae_of_pairing {f k : ℝ → ℂ}
    (hf : LocallyIntegrable f) (hk : LocallyIntegrable k)
    (h : ∀ g : 𝓢(ℝ, ℂ), (∫ x, g x • f x) = ∫ x, g x • k x) :
    f =ᵐ[volume] k := by
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hk) (fun g hg hc => by
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) :=
      Complex.ofRealCLM.contDiff.comp hg
    have he := h (hc'.toSchwartzMap hg')
    have hi (q : ℝ → ℂ) (hq : LocallyIntegrable q) : Integrable (fun x => g x • q x) :=
      hq.integrable_smul_left_of_hasCompactSupport hg.continuous hc
    change (∫ x, (g x : ℂ) • f x) = ∫ x, (g x : ℂ) • k x at he
    have he' : (∫ x, g x • f x) = ∫ x, g x • k x := by
      simpa only [smul_eq_mul, ← Complex.real_smul] using he
    change (∫ x, g x • (f x - k x)) = 0
    simp_rw [smul_sub]
    rw [integral_sub (hi f hf) (hi k hk), he', sub_self])
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

private lemma fixed_fourier_cont {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.2 hf)]
  exact (Real.Lp.fourierTransform _).continuous

-- Inversion gives a continuous representative that vanishes up to the boundary at zero.
private lemma fixed_inverse_zero {b : ℝ → ℂ} (hb : Integrable b)
    (hB : Integrable (𝓕 b)) (hneg : ∀ t < 0, b t = 0) : ∫ w, 𝓕 b w = 0 := by
  have hc : Continuous (𝓕⁻ (𝓕 b)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hB)]
    exact (Real.Lp.fourierTransformInv _).continuous
  have hae : (𝓕⁻ (𝓕 b)) =ᵐ[volume] b := by
    apply fixed_ae_of_pairing hc.locallyIntegrable hb.locallyIntegrable
    intro g
    rw [fixed_inv_pairing _ hB, fixed_pairing _ hb, FourierTransform.fourier_fourierInv_eq]
  have hz : EqOn (𝓕⁻ (𝓕 b)) (fun _ => 0) (Iio 0) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Iio hc.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae (s := Iio (0 : ℝ)) hae,
      ae_restrict_mem (μ := volume) measurableSet_Iio] with x hx hmem
    exact hx.trans (hneg x hmem)
  have hzero : 𝓕⁻ (𝓕 b) 0 = 0 := by
    have hclosed : IsClosed {x | 𝓕⁻ (𝓕 b) x = (0 : ℂ)} := isClosed_eq hc continuous_const
    exact closure_minimal hz hclosed (by simp [closure_Iio] : (0 : ℝ) ∈ closure (Iio 0))
  simpa [Real.fourierInv_eq] using hzero

private lemma fixed_plancherel {f : ℝ → ℂ} (hf : Integrable f)
    (h₂ : MemLp f 2) (hF₂ : MemLp (𝓕 f) 2) :
    (∫ w, ‖𝓕 f w‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 h₂.toLp
  have hG : (G : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
    apply fixed_ae_of_pairing ((Lp.memLp G).locallyIntegrable (by simp)) (hF₂.locallyIntegrable (by simp))
    intro g
    have he := congrArg (fun D : 𝓢'(ℝ, ℂ) => D g)
      (Lp.fourier_toTemperedDistribution_eq h₂.toLp)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at he
    rw [fixed_pairing f hf g, ← he]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx]
  have hn (F : Lp ℂ 2 (volume : Measure ℝ)) :
      ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
      ← integral_re (L2.integrable_inner F F)]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  calc
    _ = ∫ w, ‖G w‖ ^ 2 := integral_congr_ae (hG.symm.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
    _ = ‖G‖ ^ 2 := (hn G).symm
    _ = ‖h₂.toLp‖ ^ 2 := by rw [show ‖G‖ = ‖h₂.toLp‖ from Lp.norm_fourier_eq _]
    _ = ∫ t, ‖(h₂.toLp : ℝ → ℂ) t‖ ^ 2 := hn _
    _ = _ := integral_congr_ae (h₂.coeFn_toLp.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

private lemma fixed_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ u, f u) = (2 * Real.pi) • ∫ w, f (2 * Real.pi * w) := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp), smul_smul,
    mul_inv_cancel₀ hp.ne', one_smul]

private lemma fixed_kernel_norm (δ x : ℝ) :
    ‖(δ : ℂ) + Complex.I * (x : ℂ)‖ ^ 2 = δ ^ 2 + x ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]

private lemma fixed_kernel_re (δ x r : ℝ) :
    ((r : ℂ) / ((δ : ℂ) + Complex.I * (x : ℂ))).re = r * δ / (δ ^ 2 + x ^ 2) := by
  rw [Complex.div_re, ← Complex.sq_norm, fixed_kernel_norm]
  simp [Complex.add_re, Complex.mul_re]

private lemma fixed_poisson (δ : ℝ) (hd : 0 < δ) :
    Integrable (fun x : ℝ => δ / (δ ^ 2 + x ^ 2)) ∧
      (∫ x : ℝ, δ / (δ ^ 2 + x ^ 2)) = Real.pi := by
  have he (x : ℝ) : δ / (δ ^ 2 + x ^ 2) = δ⁻¹ * (1 + (δ⁻¹ * x) ^ 2)⁻¹ := by
    have h₁ : δ ^ 2 + x ^ 2 ≠ 0 := by positivity
    have h₂ : 1 + (δ⁻¹ * x) ^ 2 ≠ 0 := by positivity
    field_simp
  simp_rw [he]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
  field_simp

-- The Cauchy kernel is the transform of a damped exponential on the positive half-line.
private lemma fixed_cauchy_time (h : ℝ → ℝ) (hm : Measurable h) (hh : Integrable h)
    (hn : ∀ v, 0 ≤ h v) (δ : ℝ) (hd : 0 < δ) :
    ∃ g : ℝ → ℂ, Integrable g ∧ (∀ t < 0, g t = 0) ∧
      ∀ w, 𝓕 g w =
        (∫ v, (h v : ℂ) / ((δ : ℂ) + Complex.I * ((2 * Real.pi * w - v : ℝ) : ℂ))) /
          (Real.pi : ℂ) := by
  let K (u t v : ℝ) : ℂ :=
    (h v : ℂ) * Complex.exp (-((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ)) * (t : ℂ))
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hE : Integrable (fun t : ℝ => Real.exp (-δ * t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (hb := by finiteness)).2 (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) 0)
  have hKnorm (u t v : ℝ) : ‖K u t v‖ = h v * Real.exp (-δ * t) := by
    simp [K, Complex.norm_exp, Complex.mul_re, Complex.add_re, abs_of_nonneg (hn v)]
  have hK (u : ℝ) : Integrable (uncurry (K u)) (μ.prod volume) := by
    have hmK : Measurable (uncurry (K u)) := by
      change Measurable (fun p : ℝ × ℝ => (h p.2 : ℂ) *
        Complex.exp (-((δ : ℂ) + Complex.I * ((u - p.2 : ℝ) : ℂ)) * (p.1 : ℂ)))
      fun_prop
    apply (integrable_prod_iff' hmK.aestronglyMeasurable).2
    constructor
    · filter_upwards with v
      have hi : AEStronglyMeasurable (fun t => K u t v) μ := by
        apply Continuous.aestronglyMeasurable
        dsimp [K]
        fun_prop
      apply (integrable_norm_iff hi).1
      simpa only [hKnorm] using hE.const_mul (h v)
    · simpa only [uncurry_apply_pair, hKnorm, integral_const_mul] using
        hh.mul_const (∫ t, Real.exp (-δ * t) ∂μ)
  let g : ℝ → ℂ := (Ici (0 : ℝ)).indicator (fun t => (∫ v, K 0 t v) / (Real.pi : ℂ))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ici).2
    (by simpa only [μ, IntegrableOn, uncurry_apply_pair, div_eq_mul_inv] using (hK 0).integral_prod_left.mul_const (Real.pi : ℂ)⁻¹)
  refine ⟨g, hg, fun t ht => indicator_of_notMem (not_le.mpr ht) _, ?_⟩
  intro w
  let u : ℝ := 2 * Real.pi * w
  rw [fixed_fourier]
  change (∫ t, g t * Complex.exp (-Complex.I * ((u * t : ℝ) : ℂ))) = _
  have hphase (t v : ℝ) :
      K 0 t v * Complex.exp (-Complex.I * ((u * t : ℝ) : ℂ)) = K u t v := by
    dsimp only [K]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  calc
    _ = (∫ t, (Ici (0 : ℝ)).indicator (fun s => (∫ v, K u s v) / (Real.pi : ℂ)) t) := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Ici (0 : ℝ)
      · simp only [g, indicator_of_mem ht]
        rw [div_mul_eq_mul_div, ← integral_mul_const]
        simp_rw [hphase]
      · simp [g, ht]
    _ = (∫ v, ∫ t, K u t v ∂μ) / (Real.pi : ℂ) := by
      rw [integral_indicator measurableSet_Ici]
      simp only [div_eq_mul_inv, integral_mul_const]
      rw [integral_integral_swap (hK u)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with v
      have hz : (-((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))).re < 0 := by
        simpa [Complex.add_re, Complex.mul_re] using neg_neg_of_pos hd
      simp only [μ, K, integral_const_mul, integral_Ici_eq_integral_Ioi]
      rw [integral_exp_mul_complex_Ioi hz]
      change (h v : ℂ) * (-Complex.exp (_ * ((0 : ℝ) : ℂ)) / -_) =
        (h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, div_eq_mul_inv, one_mul,
        div_eq_mul_inv]

private lemma fixed_poisson_mean (h : ℝ → ℝ) (hm : Measurable h) (hh : Integrable h)
    (hn : ∀ v, 0 ≤ h v) (δ : ℝ) (hd : 0 < δ) :
    let Q : ℝ → ℝ := fun u => (∫ v, h v * (δ / (δ ^ 2 + (u - v) ^ 2))) / Real.pi
    Integrable Q ∧ (∫ u, Q u) = ∫ v, h v := by
  dsimp only
  let k : ℝ → ℝ := fun x => δ / (δ ^ 2 + x ^ 2)
  have hk := fixed_poisson δ hd
  let F (u v : ℝ) := h v * k (u - v)
  have hF : Integrable (uncurry F) (volume.prod volume) := by
    have hmF : Measurable (uncurry F) := by
      change Measurable (fun p : ℝ × ℝ => h p.2 * (δ / (δ ^ 2 + (p.1 - p.2) ^ 2)))
      fun_prop
    apply (integrable_prod_iff' hmF.aestronglyMeasurable).2
    constructor
    · filter_upwards with v
      exact (hk.1.comp_sub_right v).const_mul (h v)
    · have he (v : ℝ) : (∫ u, ‖F u v‖) = h v * Real.pi := by
        have hpos (u : ℝ) : 0 ≤ F u v := mul_nonneg (hn v) (div_nonneg hd.le (by positivity))
        simp only [Real.norm_of_nonneg (hpos _), F, integral_const_mul]
        rw [integral_sub_right_eq_self k]
        exact congrArg (h v * ·) hk.2
      simpa only [uncurry_apply_pair, he] using hh.mul_const Real.pi
  constructor
  · simpa only [uncurry_apply_pair, F, k, div_eq_mul_inv] using hF.integral_prod_left.mul_const Real.pi⁻¹
  · change (∫ u, (∫ v, F u v) / Real.pi) = _
    simp only [div_eq_mul_inv, integral_mul_const]
    rw [integral_integral_swap hF]
    simp only [F, integral_const_mul, integral_sub_right_eq_self k,
      show (∫ x, k x) = Real.pi from hk.2, integral_mul_const]
    field_simp

theorem Conjectures.Goldbach.FixedEvenCausalEnergyUniform : (by
  classical
  exact ∀ (h : ℝ → ℝ), Measurable h → HasCompactSupport h →
    (∀ v, 0 ≤ h v) → (∃ M : ℝ, ∀ v, h v ≤ M) →
    let P : ℝ → ℝ → ℂ := fun δ u =>
      (∫ v : ℝ, (h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))) / (Real.pi : ℂ)
    let A : ℝ → ℝ → ℂ := fun δ u => Complex.exp (-P δ u)
    ∀ δ : ℝ, 0 < δ → ∀ a : ℝ → ℂ,
    (MeasureTheory.Integrable a ∧ MeasureTheory.Integrable (fun t => ‖a t‖ ^ 2) ∧
      (∀ t : ℝ, t < 0 → a t = 0) ∧
      (∀ u : ℝ, A δ u - 1 =
        ∫ t in Set.Ici (0 : ℝ), a t * Complex.exp (-Complex.I * ((u * t : ℝ) : ℂ)))) →
    MeasureTheory.Integrable (fun u => (1 - A δ u).re) ∧
    (∫ u : ℝ, (1 - A δ u).re) = (∫ v : ℝ, h v) ∧
    (∫ t : ℝ, ‖a t‖ ^ 2) ≤ (∫ v : ℝ, h v) / Real.pi) := by
  classical
  intro h hmeas hcompact hnonneg hbounded P A δ hδ a ha
  rcases ha with ⟨ha₁, ha₂, haneg, haF⟩
  obtain ⟨M, hM⟩ := hbounded
  have hh : Integrable h := by
    have : IsFiniteMeasure (volume.restrict (tsupport h)) :=
      ⟨by simpa using hcompact.measure_lt_top (μ := volume)⟩
    have hi : IntegrableOn h (tsupport h) :=
      Integrable.of_bound hmeas.aestronglyMeasurable M
        (Eventually.of_forall fun v => by simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg v)] using hM v)
    apply ((integrable_indicator_iff hcompact.measurableSet).2 hi).congr
    filter_upwards with v
    by_cases hv : v ∈ tsupport h
    · exact indicator_of_mem hv h
    · rw [indicator_of_notMem hv, image_eq_zero_of_notMem_tsupport hv]
  let J (u v : ℝ) : ℂ := (h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))
  have hden (x : ℝ) : δ ≤ ‖(δ : ℂ) + Complex.I * (x : ℂ)‖ := by
    exact (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (norm_nonneg _) (by rw [fixed_kernel_norm]; linarith [sq_nonneg x]))
  have hJ (u : ℝ) : Integrable (J u) := by
    apply (hh.div_const δ).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [J]
      fun_prop
    · filter_upwards with v
      simp only [J, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg v)]
      exact div_le_div_of_nonneg_left (hnonneg v) hδ (hden (u - v))
  have hPnorm (u : ℝ) : ‖P δ u‖ ≤ (∫ v, h v) / δ / Real.pi := by
    change ‖(∫ v, J u v) / (Real.pi : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    rw [← integral_div]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hJ u).norm (hh.div_const δ) ?_)
    intro v
    simp only [J, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg v)]
    exact div_le_div_of_nonneg_left (hnonneg v) hδ (hden (u - v))
  have hPre (u : ℝ) :
      (P δ u).re = (∫ v, h v * (δ / (δ ^ 2 + (u - v) ^ 2))) / Real.pi := by
    change ((∫ v, J u v) / (Real.pi : ℂ)).re = _
    rw [Complex.div_ofReal_re]
    congr 1
    change RCLike.re (∫ v, J u v) = _
    rw [← integral_re (hJ u)]
    apply integral_congr_ae
    filter_upwards with v
    change ((h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))).re = _
    rw [fixed_kernel_re, mul_div_assoc]
  have hPpos (u : ℝ) : 0 ≤ (P δ u).re := by
    rw [hPre]
    exact div_nonneg (integral_nonneg fun v =>
      mul_nonneg (hnonneg v) (div_nonneg hδ.le (by positivity))) Real.pi_pos.le
  have hPmean : Integrable (fun u => (P δ u).re) ∧
      (∫ u, (P δ u).re) = ∫ v, h v := by
    simpa only [hPre] using fixed_poisson_mean h hmeas hh hnonneg δ hδ
  obtain ⟨g, hg, hgneg, hgF⟩ := fixed_cauchy_time h hmeas hh hnonneg δ hδ
  have hgP (w : ℝ) : 𝓕 g w = P δ (2 * Real.pi * w) := hgF w
  have hPc : Continuous (P δ) := by
    have he : P δ = fun u => 𝓕 g (u / (2 * Real.pi)) := by
      funext u
      rw [hgP, mul_div_cancel₀ u (by positivity : 2 * Real.pi ≠ 0)]
    rw [he]
    exact (fixed_fourier_cont hg).comp (continuous_id.div_const _)
  -- Compact support supplies a square-integrable majorant for the Cauchy transform.
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le.mp hcompact.isBounded)
  let C : ℝ := 2 + (1 + 2 * R ^ 2) / δ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hratio (u v : ℝ) (hv : v ∈ tsupport h) :
      Real.sqrt (1 + u ^ 2) ≤ Real.sqrt C * ‖(δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ)‖ := by
    have hR' : |v| ≤ R := by simpa [Real.norm_eq_abs] using hR v hv
    have hv₂ : v ^ 2 ≤ R ^ 2 := by
      nlinarith [sq_abs v, abs_nonneg v]
    have hCd : C * δ ^ 2 = 2 * δ ^ 2 + 1 + 2 * R ^ 2 := by
      dsimp [C]
      field_simp
      ring
    have hCt : 2 ≤ C := by dsimp [C]; linarith [div_nonneg (by positivity : 0 ≤ 1 + 2 * R ^ 2) (sq_nonneg δ)]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hC, fixed_kernel_norm, mul_add, hCd]
    nlinarith [sq_nonneg (u - 2 * v), mul_nonneg (sub_nonneg.mpr hCt) (sq_nonneg (u - v))]
  have hdecay (u : ℝ) :
      ‖P δ u‖ ≤ ((∫ v, h v) * Real.sqrt C / Real.pi) / Real.sqrt (1 + u ^ 2) := by
    have hs : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
    change ‖(∫ v, J u v) / (Real.pi : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hu : ∀ v, ‖J u v‖ ≤ h v * (Real.sqrt C / Real.sqrt (1 + u ^ 2)) := by
      intro v
      by_cases hv : v ∈ tsupport h
      · change ‖(h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))‖ ≤ _
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg v), ← mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (hnonneg v)
        exact (div_le_div_iff₀ (hδ.trans_le (hden (u - v))) hs).2 (by simpa using hratio u v hv)
      · simp [J, image_eq_zero_of_notMem_tsupport hv]
    calc
      _ ≤ (∫ v, h v * (Real.sqrt C / Real.sqrt (1 + u ^ 2))) / Real.pi := by
        apply div_le_div_of_nonneg_right _ Real.pi_pos.le
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono (hJ u).norm (hh.mul_const _) hu)
      _ = _ := by rw [integral_mul_const]; ring
  have hPsq : Integrable (fun u => ‖P δ u‖ ^ 2) := by
    let D := (∫ v, h v) * Real.sqrt C / Real.pi
    refine (integrable_inv_one_add_sq.const_mul (D ^ 2)).mono'
      (by fun_prop) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have he := pow_le_pow_left₀ (norm_nonneg _) (hdecay u) 2
    change ‖P δ u‖ ^ 2 ≤ D ^ 2 * (1 + u ^ 2)⁻¹
    change ‖P δ u‖ ^ 2 ≤ (D / Real.sqrt (1 + u ^ 2)) ^ 2 at he
    rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv] at he
    exact he
  let B : ℝ → ℂ := fun u => A δ u - 1 + P δ u
  have hBi : Integrable B := by
    let L := (∫ v, h v) / δ / Real.pi
    apply (hPsq.mul_const (Real.exp L)).mono'
    · have hBc : Continuous B := by
        change Continuous (fun u => Complex.exp (-P δ u) - 1 + P δ u)
        fun_prop
      exact hBc.aestronglyMeasurable
    · filter_upwards with u
      have he := Complex.norm_exp_sub_sum_le_norm_mul_exp (-P δ u) 2
      rw [show (∑ m ∈ Finset.range 2, (-P δ u) ^ m / (m.factorial : ℂ)) =
        1 - P δ u by simp [Finset.sum_range_succ, sub_eq_add_neg]] at he
      change ‖Complex.exp (-P δ u) - 1 + P δ u‖ ≤ _
      rw [show Complex.exp (-P δ u) - 1 + P δ u =
        Complex.exp (-P δ u) - (1 - P δ u) by ring]
      exact he.trans (by rw [norm_neg]; gcongr; exact hPnorm u)
  have haF' (w : ℝ) : 𝓕 a w = A δ (2 * Real.pi * w) - 1 := by
    rw [fixed_fourier, haF]
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ici (0 : ℝ)
    · simp [ht]
    · have ht' : t < 0 := lt_of_not_ge ht
      simp [ht, haneg t ht']
  have hBF (w : ℝ) : 𝓕 (a + g) w = B (2 * Real.pi * w) := by
    change 𝓕 (a + g) w = (A δ (2 * Real.pi * w) - 1) + P δ (2 * Real.pi * w)
    rw [← haF', ← hgP]
    simp only [fixed_fourier, Pi.add_apply, add_mul]
    have hi (f : ℝ → ℂ) (hf : Integrable f) :
        Integrable (fun t => f t * Complex.exp (-Complex.I * ((2 * Real.pi * w * t : ℝ) : ℂ))) := by
      simpa only [mul_comm] using hf.bdd_mul
        (f := fun t => Complex.exp (-Complex.I * ((2 * Real.pi * w * t : ℝ) : ℂ)))
        (c := 1) (by fun_prop) (Eventually.of_forall fun t => by
          simp [Complex.norm_exp, Complex.mul_re])
    exact integral_add (hi a ha₁) (hi g hg)
  have hBzero : (∫ u, B u) = 0 := by
    have hBc : Integrable (𝓕 (a + g)) := by
      rw [show 𝓕 (a + g) = fun w => B (2 * Real.pi * w) from funext hBF]
      exact hBi.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)
    rw [fixed_scale B]
    simp_rw [← hBF]
    rw [fixed_inverse_zero (ha₁.add hg) hBc
      (fun t ht => by simp [Pi.add_apply, haneg t ht, hgneg t ht]), smul_zero]
  have hre (u : ℝ) : (1 - A δ u).re = (P δ u).re - (B u).re := by
    simp only [B, Complex.sub_re, Complex.add_re]
    ring
  have hBre : Integrable (fun u => (B u).re) := hBi.re
  have hAi : Integrable (fun u => (1 - A δ u).re) := by
    rw [show (fun u => (1 - A δ u).re) =
      (fun u => (P δ u).re) - (fun u => (B u).re) from funext hre]
    exact hPmean.1.sub hBre
  have hAmean : (∫ u, (1 - A δ u).re) = ∫ v, h v := by
    simp_rw [hre]
    rw [integral_sub hPmean.1 hBre, hPmean.2]
    change (∫ v, h v) - (∫ u, RCLike.re (B u)) = _
    rw [integral_re hBi, hBzero]
    simp
  have hineq (u : ℝ) : ‖A δ u - 1‖ ^ 2 ≤ 2 * (1 - A δ u).re := by
    have hAn : ‖A δ u‖ ≤ 1 := by
      change ‖Complex.exp (-P δ u)‖ ≤ 1
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hPpos u)
    have hAn₂ : ‖A δ u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (A δ u)]
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
    simp only [map_one, mul_one, Complex.sub_re, Complex.one_re]
    linarith
  have hFi : Integrable (fun w => ‖𝓕 a w‖ ^ 2) :=
    ((hAi.const_mul 2).comp_mul_left' (by positivity : 2 * Real.pi ≠ 0)).mono'
      (((fixed_fourier_cont ha₁).norm.pow 2).aestronglyMeasurable) (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (sq_nonneg _), haF']
        exact hineq (2 * Real.pi * w))
  have henergy := fixed_plancherel ha₁
    ((memLp_two_iff_integrable_sq_norm ha₁.aestronglyMeasurable).2 ha₂)
    ((memLp_two_iff_integrable_sq_norm (fixed_fourier_cont ha₁).aestronglyMeasurable).2 hFi)
  refine ⟨hAi, hAmean, ?_⟩
  have hle := integral_mono hFi
    ((hAi.const_mul 2).comp_mul_left' (by positivity : 2 * Real.pi ≠ 0))
    (fun w => by
      rw [haF']
      exact hineq (2 * Real.pi * w))
  simp only [henergy, integral_const_mul] at hle
  rw [Measure.integral_comp_mul_left (fun u => (1 - A δ u).re), hAmean,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), smul_eq_mul] at hle
  convert hle using 1
  field_simp
