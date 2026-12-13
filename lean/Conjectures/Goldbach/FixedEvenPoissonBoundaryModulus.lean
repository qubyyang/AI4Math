import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private noncomputable def boundaryKernel (u δ v : ℝ) : ℝ :=
  ProbabilityTheory.cauchyPDFReal u (Real.toNNReal δ) v

private theorem boundaryKernel_formula {u δ v : ℝ} (hδ : 0 < δ) :
    boundaryKernel u δ v = (δ / Real.pi) / ((v - u)^2 + δ^2) := by
  rw [boundaryKernel, ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal _ hδ.le]
  ring

private theorem boundaryKernel_nonneg (u δ v : ℝ) : 0 ≤ boundaryKernel u δ v := by
  unfold boundaryKernel ProbabilityTheory.cauchyPDFReal
  positivity

private theorem boundaryKernel_measurable (u δ : ℝ) : Measurable (boundaryKernel u δ) :=
  ProbabilityTheory.measurable_cauchyPDFReal _ _

private theorem boundaryKernel_integrable (u δ : ℝ) : Integrable (boundaryKernel u δ) :=
  ProbabilityTheory.integrable_cauchyPDFReal _

private theorem boundaryKernel_mass (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ v, boundaryKernel u δ v = 1 :=
  ProbabilityTheory.integral_cauchyPDFReal_eq_one u (by
    intro h
    have hz := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp [Real.coe_toNNReal _ hδ.le, hδ.ne'] at hz)

private theorem boundaryKernel_mul_integrable {u δ C : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ C) :
    Integrable (fun v => boundaryKernel u δ v * f v) := by
  apply ((boundaryKernel_integrable u δ).const_mul C).mono'
  · exact ((boundaryKernel_measurable u δ).mul hf).aestronglyMeasurable
  · exact ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boundaryKernel_nonneg u δ v), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb v) (boundaryKernel_nonneg u δ v)

private theorem boundaryKernel_levels {u δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    {v | t < boundaryKernel u δ v} = ∅ ∨
      ∃ r : ℝ, 0 < r ∧ {v | t < boundaryKernel u δ v} = Ioo (u - r) (u + r) := by
  let b := (δ / Real.pi) / t - δ^2
  have equivalence (v : ℝ) : t < boundaryKernel u δ v ↔ (v - u)^2 < b := by
    rw [boundaryKernel_formula hδ, lt_div_iff₀ (by positivity)]
    dsimp [b]
    rw [lt_sub_iff_add_lt, lt_div_iff₀ ht]
    rw [mul_comm t]
  by_cases hb : 0 < b
  · right
    refine ⟨Real.sqrt b, Real.sqrt_pos.2 hb, ?_⟩
    have hs := Real.sq_sqrt hb.le
    ext v
    change (t < boundaryKernel u δ v) ↔ u - Real.sqrt b < v ∧ v < u + Real.sqrt b
    have hv : (v - u)^2 < b ↔ |v - u| < Real.sqrt b := by
      nth_rw 1 [← hs]
      rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [equivalence, hv, abs_lt]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · left
    ext v
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, equivalence]
    exact not_lt_of_ge ((le_of_not_gt hb).trans (sq_nonneg _))

-- Layer cake reduces the weighted comparison to the masses of centered intervals.
private theorem boundaryKernel_compare {f g : ℝ → ℝ} {u δ : ℝ}
    (hδ : 0 < δ) (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ v, 0 ≤ f v) (hg₀ : ∀ v, 0 ≤ g v)
    (hfK : Integrable (fun v => boundaryKernel u δ v * f v))
    (hgK : Integrable (fun v => boundaryKernel u δ v * g v))
    (hball : ∀ r > 0, IntegrableOn f (Ioo (u - r) (u + r)) ∧
      IntegrableOn g (Ioo (u - r) (u + r)) ∧
      (∫ v in Ioo (u - r) (u + r), f v) ≤ ∫ v in Ioo (u - r) (u + r), g v) :
    (∫ v, boundaryKernel u δ v * f v) ≤ ∫ v, boundaryKernel u δ v * g v := by
  let K := boundaryKernel u δ
  have layer (a : ℝ → ℝ) (ha : Measurable a) (ha₀ : ∀ v, 0 ≤ a v) :
      (∫⁻ v, ENNReal.ofReal (K v * a v)) =
        ∫⁻ t in Ioi 0, (volume.withDensity (fun v => ENNReal.ofReal (a v))) {v | t < K v} := by
    simp_rw [mul_comm (K _), ENNReal.ofReal_mul (ha₀ _)]
    have hd := lintegral_withDensity_eq_lintegral_mul volume ha.ennreal_ofReal
      (boundaryKernel_measurable u δ).ennreal_ofReal
    simp only [Pi.mul_apply] at hd
    rw [← hd]
    exact lintegral_eq_lintegral_meas_lt _ (ae_of_all _ (boundaryKernel_nonneg u δ))
      (boundaryKernel_measurable u δ).aemeasurable
  apply (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun v => mul_nonneg (boundaryKernel_nonneg u δ v) (hg₀ v))).1
  rw [ofReal_integral_eq_lintegral_ofReal hfK
        (ae_of_all _ fun v => mul_nonneg (boundaryKernel_nonneg u δ v) (hf₀ v)),
      ofReal_integral_eq_lintegral_ofReal hgK
        (ae_of_all _ fun v => mul_nonneg (boundaryKernel_nonneg u δ v) (hg₀ v)),
      layer f hf hf₀, layer g hg hg₀]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  rcases boundaryKernel_levels (u := u) hδ ht with he | ⟨r, hr, he⟩
  · simp [K, he]
  · obtain ⟨hfi, hgi, hle⟩ := hball r hr
    change (volume.withDensity (fun v => ENNReal.ofReal (f v))) {v | t < boundaryKernel u δ v} ≤
      (volume.withDensity (fun v => ENNReal.ofReal (g v))) {v | t < boundaryKernel u δ v}
    rw [he, withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
      ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf₀),
      ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg₀)]
    exact ENNReal.ofReal_le_ofReal hle

private theorem boundaryKernel_tail {u δ R v : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hv : v ∉ Ioo (u - R) (u + R)) :
    boundaryKernel u δ v ≤ (2 * δ / R) * boundaryKernel u R v := by
  have hdist : R ≤ |v - u| := by
    by_contra! h
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    exact hv ⟨by linarith, by linarith⟩
  have hsq : R^2 ≤ (v - u)^2 := by
    rw [← sq_abs (v - u)]
    exact pow_le_pow_left₀ hR.le hdist 2
  rw [boundaryKernel_formula hδ, boundaryKernel_formula hR]
  have he : (2 * δ / R) * ((R / Real.pi) / ((v - u)^2 + R^2)) =
      (δ / Real.pi) * (2 / ((v - u)^2 + R^2)) := by
    have hn : (v - u)^2 + R^2 ≠ 0 := by positivity
    field_simp [hR.ne', Real.pi_ne_zero]
  rw [he, div_eq_mul_inv (δ / Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg δ]

private theorem boundary_boundedOnBall {u r C : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ C) :
    IntegrableOn f (Ioo (u - r) (u + r)) := by
  apply IntegrableOn.of_bound (C := C) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    hf.aestronglyMeasurable
  exact ae_of_all _ fun v => by simpa only [Real.norm_eq_abs] using hb v

private theorem boundaryKernel_average_zero {u C : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hf₀ : ∀ v, 0 ≤ f v) (hfC : ∀ v, f v ≤ C)
    (havg : Tendsto (fun r : ℝ => (∫ v in Ioo (u - r) (u + r), f v) / (2 * r))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0)) :
    Tendsto (fun δ : ℝ => ∫ v, boundaryKernel u δ v * f v)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
  have hC : 0 ≤ C := (hf₀ u).trans (hfC u)
  have hfabs : ∀ v, |f v| ≤ C := fun v => (abs_of_nonneg (hf₀ v)).trans_le (hfC v)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun δ =>
      ha.trans_le (integral_nonneg fun v => mul_nonneg (boundaryKernel_nonneg u δ v) (hf₀ v))
  · intro ε hε
    have hav := (tendsto_order.1 havg).2 (ε / 2) (half_pos hε)
    obtain ⟨T, hT, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hav
    change 0 < T at hT
    let R := T / 2
    have hR : 0 < R := half_pos hT
    let S := Ioo (u - R) (u + R)
    have hS : MeasurableSet S := measurableSet_Ioo
    let fNear := S.indicator f
    have hfNear : Measurable fNear := hf.indicator hS
    have hfNear₀ : ∀ v, 0 ≤ fNear v := fun v => indicator_nonneg (fun x _ => hf₀ x) v
    have hfNear_le : ∀ v, fNear v ≤ f v := fun v => indicator_le_self' (fun x _ => hf₀ x) v
    have hfNear_abs : ∀ v, |fNear v| ≤ C := fun v =>
      (abs_of_nonneg (hfNear₀ v)).trans_le ((hfNear_le v).trans (hfC v))
    -- For radii above R, use the total mass of the truncated function on S.
    have hball (r : ℝ) (hr : 0 < r) : (∫ v in Ioo (u - r) (u + r), fNear v) ≤
        ∫ _ in Ioo (u - r) (u + r), ε / 2 := by
      have havg_le (s : ℝ) (hs : 0 < s) (hsR : s ≤ R) :
          (∫ v in Ioo (u - s) (u + s), f v) ≤ (ε / 2) * (2 * s) := by
        have hh : s ∈ Ioo (0 : ℝ) T := ⟨hs, by dsimp [R] at hsR; linarith⟩
        have hk := hsmall hh
        change (∫ v in Ioo (u - s) (u + s), f v) / (2 * s) < ε / 2 at hk
        exact ((div_lt_iff₀ (by positivity)).1 hk).le
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith : u - r ≤ u + r)]
      have hm : u + r - (u - r) = 2 * r := by ring
      rw [hm, mul_comm (2 * r)]
      by_cases hrR : r ≤ R
      · apply le_trans (setIntegral_mono_on (boundary_boundedOnBall hfNear hfNear_abs)
            (boundary_boundedOnBall hf hfabs) measurableSet_Ioo (fun v _ => hfNear_le v))
        exact havg_le r hr hrR
      · have hi : Integrable fNear :=
          (integrable_indicator_iff hS).2 (boundary_boundedOnBall hf hfabs)
        calc
          (∫ v in Ioo (u - r) (u + r), fNear v) ≤ ∫ v, fNear v :=
            setIntegral_le_integral hi (ae_of_all _ hfNear₀)
          _ = ∫ v in S, f v := integral_indicator hS
          _ ≤ (ε / 2) * (2 * R) := havg_le R hR le_rfl
          _ ≤ (ε / 2) * (2 * r) := by gcongr; exact le_of_not_ge hrR
    have hlinear : Tendsto (fun δ : ℝ => (2 * δ / R) * C)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun δ : ℝ => (2 * δ / R) * C) := by fun_prop
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hlinear).2 (ε / 2) (half_pos hε)]
      with δ hδ hδC
    change 0 < δ at hδ
    have hnear : (∫ v in S, boundaryKernel u δ v * f v) ≤ ε / 2 := by
      have he : (fun v => boundaryKernel u δ v * fNear v) =
          S.indicator (fun v => boundaryKernel u δ v * f v) := by
        funext v
        by_cases hv : v ∈ S <;> simp [fNear, hv]
      have hcomp := boundaryKernel_compare hδ hfNear measurable_const hfNear₀
        (fun _ => (half_pos hε).le) (boundaryKernel_mul_integrable hfNear hfNear_abs)
        (boundaryKernel_mul_integrable (f := fun _ => ε / 2) measurable_const (fun _ => le_rfl))
        (fun r hr => ⟨boundary_boundedOnBall hfNear hfNear_abs,
          boundary_boundedOnBall (f := fun _ => ε / 2) measurable_const (fun _ => le_rfl), hball r hr⟩)
      rw [he, integral_indicator hS, integral_mul_const, boundaryKernel_mass u hδ, one_mul] at hcomp
      exact hcomp
    have hfar : (∫ v in Sᶜ, boundaryKernel u δ v * f v) ≤ (2 * δ / R) * C := by
      calc
        (∫ v in Sᶜ, boundaryKernel u δ v * f v) ≤
            ∫ v in Sᶜ, ((2 * δ / R) * C) * boundaryKernel u R v := by
          apply setIntegral_mono_on (boundaryKernel_mul_integrable hf hfabs).integrableOn
            ((boundaryKernel_integrable u R).const_mul _).integrableOn hS.compl
          intro v hv
          calc
            boundaryKernel u δ v * f v ≤ boundaryKernel u δ v * C :=
              mul_le_mul_of_nonneg_left (hfC v) (boundaryKernel_nonneg u δ v)
            _ ≤ ((2 * δ / R) * boundaryKernel u R v) * C :=
              mul_le_mul_of_nonneg_right (boundaryKernel_tail hδ hR hv) hC
            _ = _ := by ring
        _ ≤ ∫ v, ((2 * δ / R) * C) * boundaryKernel u R v :=
          setIntegral_le_integral ((boundaryKernel_integrable u R).const_mul _)
            (ae_of_all _ fun v => mul_nonneg (by positivity) (boundaryKernel_nonneg u R v))
        _ = _ := by rw [integral_const_mul, boundaryKernel_mass u hR, mul_one]
    rw [← integral_add_compl hS (boundaryKernel_mul_integrable hf hfabs)]
    linarith

theorem Conjectures.Goldbach.FixedEvenPoissonBoundaryModulus : (by
  classical
  exact ∀ (h : ℝ → ℝ), Measurable h → HasCompactSupport h →
    (∀ v, 0 ≤ h v) → (∃ M : ℝ, ∀ v, h v ≤ M) →
    let P : ℝ → ℝ → ℂ := fun δ u =>
      (∫ v : ℝ, (h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))) / (Real.pi : ℂ)
    let A : ℝ → ℝ → ℂ := fun δ u => Complex.exp (-P δ u)
    (∀ δ : ℝ, 0 < δ → ∀ u : ℝ, ‖A δ u‖ ≤ 1) ∧
    (∀ u : ℝ,
      Filter.Tendsto (fun r : ℝ =>
        (∫ v in Set.Ioo (u - r) (u + r), |h v - h u|) / (2 * r))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) →
      Filter.Tendsto (fun δ : ℝ => ‖A δ u‖)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.exp (-h u))))) := by
  intro h hmeas hcompact hnonneg hbounded
  obtain ⟨M, hM⟩ := hbounded
  let P : ℝ → ℝ → ℂ := fun δ u =>
    (∫ v : ℝ, (h v : ℂ) / ((δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ))) / (Real.pi : ℂ)
  let A : ℝ → ℝ → ℂ := fun δ u => Complex.exp (-P δ u)
  have hre (δ : ℝ) (hδ : 0 < δ) (u : ℝ) :
      (P δ u).re = ∫ v, boundaryKernel u δ v * h v := by
    let den : ℝ → ℂ := fun v => (δ : ℂ) + Complex.I * ((u - v : ℝ) : ℂ)
    let F : ℝ → ℂ := fun v => (h v : ℂ) / den v
    have hden_re (v : ℝ) : (den v).re = δ := by
      simp [den, Complex.mul_re]
    have hden_im (v : ℝ) : (den v).im = u - v := by
      simp [den, Complex.mul_im]
    have hden (v : ℝ) : δ ≤ ‖den v‖ := by
      simpa only [hden_re, abs_of_pos hδ] using Complex.abs_re_le_norm (den v)
    have hFm : Measurable F := by
      dsimp only [F, den]
      fun_prop
    have hFi : Integrable F := by
      apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport h)
      · apply IntegrableOn.of_bound (C := M / δ) hcompact.measure_lt_top hFm.aestronglyMeasurable
        apply ae_of_all
        intro v
        change ‖(h v : ℂ) / den v‖ ≤ M / δ
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg v)]
        calc
          h v / ‖den v‖ ≤ h v / δ := div_le_div_of_nonneg_left (hnonneg v) hδ (hden v)
          _ ≤ M / δ := div_le_div_of_nonneg_right (hM v) hδ.le
      · intro v hv
        have hz : h v = 0 := by
          by_contra hne
          exact hv (subset_tsupport h hne)
        simp [F, hz]
    change ((∫ v, F v) / (Real.pi : ℂ)).re = _
    rw [Complex.div_ofReal_re]
    have hint : (∫ v, F v).re = ∫ v, (F v).re := (integral_re hFi).symm
    rw [hint, ← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro v
    change (F v).re / Real.pi = boundaryKernel u δ v * h v
    rw [boundaryKernel_formula hδ]
    simp only [F, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, hden_re, hden_im,
      Complex.normSq_apply, zero_mul]
    rw [show δ * δ + (u - v) * (u - v) = (v - u)^2 + δ^2 by ring]
    ring
  have hmod (δ u : ℝ) : ‖A δ u‖ = Real.exp (-(P δ u).re) := by
    change ‖Complex.exp (-P δ u)‖ = _
    rw [Complex.norm_exp, Complex.neg_re]
  constructor
  · intro δ hδ u
    change ‖A δ u‖ ≤ 1
    rw [hmod, ← Real.exp_zero, Real.exp_le_exp, hre δ hδ]
    exact neg_nonpos.mpr (integral_nonneg fun v =>
      mul_nonneg (boundaryKernel_nonneg u δ v) (hnonneg v))
  · intro u hu
    change Tendsto (fun δ => ‖A δ u‖) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (Real.exp (-h u)))
    have habs (v : ℝ) : |h v - h u| ≤ M := by
      exact abs_le.mpr ⟨by linarith [hnonneg v, hM u], by linarith [hnonneg u, hM v]⟩
    have hmeas_abs : Measurable (fun v => |h v - h u|) := by fun_prop
    have herr := boundaryKernel_average_zero hmeas_abs (fun v => abs_nonneg (h v - h u)) habs hu
    have hP : Tendsto (fun δ => (P δ u).re)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (h u)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ herr
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      change 0 < δ at hδ
      rw [Real.dist_eq, hre δ hδ]
      have hconst : (∫ v, boundaryKernel u δ v * h u) = h u := by
        rw [integral_mul_const, boundaryKernel_mass u hδ, one_mul]
      have hi := boundaryKernel_mul_integrable (u := u) (δ := δ) hmeas
        (fun v => (abs_of_nonneg (hnonneg v)).trans_le (hM v))
      have hic := (boundaryKernel_integrable u δ).mul_const (h u)
      nth_rw 1 [← hconst]
      rw [← integral_sub hi hic, ← Real.norm_eq_abs]
      calc
        ‖∫ v, boundaryKernel u δ v * h v - boundaryKernel u δ v * h u‖ ≤
          ∫ v, ‖boundaryKernel u δ v * h v - boundaryKernel u δ v * h u‖ :=
          norm_integral_le_integral_norm _
        _ = ∫ v, boundaryKernel u δ v * |h v - h u| := by
          apply integral_congr_ae
          exact ae_of_all _ fun v => by
            change ‖boundaryKernel u δ v * h v - boundaryKernel u δ v * h u‖ =
              boundaryKernel u δ v * |h v - h u|
            rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (boundaryKernel_nonneg u δ v)]
    simp_rw [hmod]
    exact Real.continuous_exp.continuousAt.tendsto.comp hP.neg
