import Mathlib
import Conjectures.Bsd.ClosureExportHwCoreMega

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
open Conjectures.Bsd.HwCoreMega.T

noncomputable section
namespace WidthProof

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

private def peak {s : Finset E} (hs : s.Nonempty) (g : E) : ℝ :=
  s.sup' hs (fun x => ⟪g, x⟫)

private def posProj (x g : E) : ℝ := max ⟪g, x⟫ 0

private lemma peak_insert [DecidableEq E] (x : E) {s : Finset E} (hs : s.Nonempty) (g : E) :
    peak (Finset.insert_nonempty x s) g = max ⟪g, x⟫ (peak hs g) :=
  Finset.sup'_insert hs (fun y => ⟪g, y⟫)

section Gaussian
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

private def avg (f : E → ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, f g ∂stdGaussian E

private lemma width_eq {s : Finset E} (hs : s.Nonempty) : width s = avg (peak hs) := by
  borelize E
  simp only [width, dite_eq_left hs, avg, peak]

private lemma avg_add {f g : E → ℝ} (hf : Integrable f (stdGaussian E))
    (hg : Integrable g (stdGaussian E)) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [integral_add hf hg, mul_add]

private lemma avg_sub {f g : E → ℝ} (hf : Integrable f (stdGaussian E))
    (hg : Integrable g (stdGaussian E)) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  rw [integral_sub hf hg, mul_sub]

private lemma avg_mul (a : ℝ) (f : E → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  unfold avg
  rw [integral_const_mul, mul_left_comm]

private lemma avg_mono {f g : E → ℝ} (hf : Integrable f (stdGaussian E))
    (hg : Integrable g (stdGaussian E)) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (integral_mono hf hg h) (Real.sqrt_nonneg _)

private lemma int_dot (x : E) : Integrable (fun g : E => ⟪g, x⟫) (stdGaussian E) :=
  (IsGaussian.integrable_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) x

private lemma int_pos (x : E) : Integrable (posProj x) (stdGaussian E) :=
  (int_dot x).sup (integrable_const (0 : ℝ))

private lemma int_peak {s : Finset E} (hs : s.Nonempty) :
    Integrable (peak hs) (stdGaussian E) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => exact int_dot x
  | cons x s hx hs ih =>
    have he : peak (Finset.cons_nonempty hx) = fun g => max ⟪g, x⟫ (peak hs g) := by
      funext g
      exact Finset.sup'_cons hs (fun y => ⟪g, y⟫)
    rw [he]
    exact (int_dot x).sup ih

private lemma dot_eq_dual (x : E) :
    (fun g : E => ⟪g, x⟫) = ⇑(InnerProductSpace.toDualMap ℝ E x) :=
  funext fun g => real_inner_comm x g

private lemma avg_dot (x : E) : avg (fun g : E => ⟪g, x⟫) = 0 := by
  rw [dot_eq_dual, avg, integral_strongDual_stdGaussian, mul_zero]

private lemma gauss_map (p : E → F) (u : F → E) (hp : Measurable p)
    (hi : ∀ g t, ⟪p g, t⟫ = ⟪g, u t⟫) (hn : ∀ t, ‖u t‖ = ‖t‖) :
    MeasurePreserving p (stdGaussian E) (stdGaussian F) := by
  refine ⟨hp, Measure.ext_of_charFun ?_⟩
  funext t
  calc
    charFun ((stdGaussian E).map p) t = charFun (stdGaussian E) (u t) := by
      rw [charFun_apply, integral_map hp.aemeasurable (by fun_prop), charFun_apply]
      simp only [hi]
    _ = charFun (stdGaussian F) t := by rw [charFun_stdGaussian, charFun_stdGaussian, hn]

private lemma avg_comp {p : E → F} (hp : MeasurePreserving p (stdGaussian E) (stdGaussian F))
    {f : F → ℝ} (hf : Integrable f (stdGaussian F)) :
    avg (fun g => f (p g)) = avg f := by
  have hm : AEStronglyMeasurable f ((stdGaussian E).map p) := by
    rw [hp.map_eq]
    exact hf.aestronglyMeasurable
  unfold avg
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq]

private lemma avg_flip {p : E → E} (hp : MeasurePreserving p (stdGaussian E) (stdGaussian E))
    {f : E → ℝ} (hf : Integrable f (stdGaussian E)) :
    avg (fun g => f g + f (p g)) = avg f + avg f := by
  have hc : Integrable (fun g => f (p g)) (stdGaussian E) :=
    hp.integrable_comp_of_integrable hf
  rw [avg_add hf hc, avg_comp hp hf]

private lemma dot_law (x : E) :
    (stdGaussian E).map (fun g => ⟪g, x⟫) = (gaussianReal 0 1).map (‖x‖ * ·) := by
  rw [dot_eq_dual, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, LinearIsometry.norm_map, gaussianReal_map_const_mul,
    mul_zero, mul_one]
  exact congrArg (gaussianReal 0) (NNReal.eq (Real.coe_toNNReal _ (sq_nonneg ‖x‖)))

private lemma normal_pos :
    Real.sqrt (2 * Real.pi) * (∫ t : ℝ, max t 0 ∂gaussianReal 0 1) = 1 := by
  have hi : (∫ t : ℝ in Set.Ioi 0, t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show -((1 : ℝ) + 1) / 2 = -1 by norm_num, Real.rpow_neg_one,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one] at h
    simpa only [Real.rpow_one, Real.rpow_two, mul_one,
      inv_mul_cancel₀ (show (1 / 2 : ℝ) ≠ 0 by norm_num)] using h
  have he : (fun t : ℝ => gaussianPDFReal 0 1 t • max t 0) =
      (Set.Ioi (0 : ℝ)).indicator (fun t =>
        (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(1 / 2 : ℝ) * t ^ 2))) := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), max_eq_left ht.le]
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
      rw [show -(t ^ 2) / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]
      ring
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht),
        max_eq_right (le_of_not_gt ht), smul_zero]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, he, integral_indicator measurableSet_Ioi,
    integral_const_mul, hi, mul_one, mul_inv_cancel₀ (by positivity)]

private lemma avg_pos (x : E) : avg (posProj x) = ‖x‖ := by
  have h : (∫ g : E, posProj x g ∂stdGaussian E) =
      ‖x‖ * ∫ t : ℝ, max t 0 ∂gaussianReal 0 1 := by
    calc
      _ = ∫ t : ℝ, max t 0 ∂((stdGaussian E).map (fun g => ⟪g, x⟫)) := by
        unfold posProj
        rw [integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by
        rw [dot_law, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
        simp only [mul_max_of_nonneg _ _ (norm_nonneg x), mul_zero]
  unfold avg
  rw [h, mul_left_comm, normal_pos, mul_one]

private lemma avg_abs (x : E) : avg (fun g : E => |⟪g, x⟫|) = 2 * ‖x‖ := by
  have he : (fun g : E => |⟪g, x⟫|) = fun g => posProj x g + posProj (-x) g := by
    funext g
    simp only [posProj, inner_neg_right, abs_eq_max_neg, max_def]
    grind
  rw [he, avg_add (int_pos x) (int_pos (-x)), avg_pos, avg_pos, norm_neg, two_mul]

end Gaussian

private lemma width_zero (x : E) : width {x} = 0 := by
  borelize E
  rw [width_eq (Finset.singleton_nonempty x)]
  exact avg_dot x

private lemma width_pos (s : Finset E) : 0 ≤ width s := by
  borelize E
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [width]
  obtain ⟨x, hx⟩ := hs
  rw [width_eq ⟨x, hx⟩, ← avg_dot x]
  exact avg_mono (int_dot x) (int_peak ⟨x, hx⟩) (fun g => Finset.le_sup' (fun y => ⟪g, y⟫) hx)

private lemma width_subset {s t : Finset E} (h : s ⊆ t) : width s ≤ width t := by
  borelize E
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simpa [width] using width_pos t
  rw [width_eq hs, width_eq (hs.mono h)]
  refine avg_mono (int_peak hs) (int_peak (hs.mono h)) fun g => ?_
  exact Finset.sup'_mono (fun y => ⟪g, y⟫) h hs

private lemma width_two [DecidableEq E] (x y : E) : width {x, y} = dist x y := by
  borelize E
  have he : peak (Finset.insert_nonempty x {y}) = fun g => posProj (x - y) g + ⟪g, y⟫ := by
    funext g
    rw [peak_insert x (Finset.singleton_nonempty y)]
    simp only [peak, Finset.sup'_singleton, posProj, inner_sub_right, max_def]
    grind
  rw [width_eq (Finset.insert_nonempty x {y}), he, avg_add (int_pos (x - y)) (int_dot y),
    avg_pos, avg_dot, add_zero, dist_eq_norm]

private lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      max (a - b) 0 + max (b - c) 0 + max (c - a) 0 := by
  simp only [max_def]
  grind

private lemma width_three [DecidableEq E] (x y z : E) :
    width {x, y, z} = (dist x y + dist y z + dist z x) / 2 := by
  borelize E
  have hs := Finset.insert_nonempty x ({y, z} : Finset E)
  have hn : MeasurePreserving (fun g : E => -g) (stdGaussian E) (stdGaussian E) :=
    gauss_map _ (fun t => -t) (by fun_prop) (by intros; simp) norm_neg
  have hp (g : E) : peak hs g = max ⟪g, x⟫ (max ⟪g, y⟫ ⟪g, z⟫) := by
    rw [peak_insert x (Finset.insert_nonempty y {z}), peak_insert y (Finset.singleton_nonempty z)]
    <;> rfl
  have he : (fun g => peak hs g + peak hs (-g)) =
      fun g => posProj (x - y) g + posProj (y - z) g + posProj (z - x) g := by
    funext g
    simp only [hp, posProj, inner_sub_right, inner_neg_left]
    exact range_three _ _ _
  have hi : Integrable (fun g => posProj (x - y) g + posProj (y - z) g) (stdGaussian E) :=
    (int_pos (x - y)).add (int_pos (y - z))
  have h := congrArg avg he
  rw [avg_flip hn (int_peak hs), avg_add hi (int_pos (z - x)),
    avg_add (int_pos (x - y)) (int_pos (y - z)), avg_pos, avg_pos, avg_pos] at h
  rw [width_eq hs, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith

private def planeProj (a : ℝ) (g : Site) : Plane := WithLp.toLp 2 ![a * g 1, a * g 2]

private lemma project_law (a : ℝ) (ha : a ^ 2 = 1) :
    MeasurePreserving (planeProj a) (stdGaussian Site) (stdGaussian Plane) := by
  refine gauss_map (planeProj a) (cloud a) ?_ ?_ ?_
  · let p : Site → Fin 2 → ℝ := fun g => ![a * g 1, a * g 2]
    have hc : Continuous p := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [p] <;> fun_prop
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hc).measurable
  · intro g t
    simp [PiLp.inner_apply, Real.inner_apply, planeProj, cloud, Fin.sum_univ_two, Fin.sum_univ_three]
    <;> ring
  · intro t
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.real_norm_sq_eq, cloud, Fin.sum_univ_two, Fin.sum_univ_three, mul_pow, ha]

private lemma width_image (r : ℝ) (s : Finset Plane) :
    width (s.image (cloud r)) = |r| * width s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp [width]
  obtain ⟨a, ha, hr⟩ : ∃ a : ℝ, a ^ 2 = 1 ∧ r = |r| * a := by
    rcases le_total 0 r with h | h
    · exact ⟨1, by norm_num, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by simp [abs_of_nonpos h]⟩
  have hi (g : Site) (x : Plane) : ⟪g, cloud r x⟫ = |r| * ⟪planeProj a g, x⟫ := by
    conv_lhs => rw [hr]
    simp [PiLp.inner_apply, Real.inner_apply, planeProj, cloud, Fin.sum_univ_two, Fin.sum_univ_three]
    <;> ring
  have he : peak (hs.image (cloud r)) = fun g => |r| * peak hs (planeProj a g) := by
    funext g
    unfold peak
    rw [Finset.sup'_image, Finset.mul₀_sup' (abs_nonneg r)]
    simp only [Function.comp_def, hi]
  rw [width_eq (hs.image (cloud r)), width_eq hs, he,
    avg_mul |r| (fun g => peak hs (planeProj a g)), avg_comp (project_law a ha) (int_peak hs)]

private def reflectSite (g : Site) : Site := WithLp.toLp 2 ![-g 0, g 1, g 2]

private lemma reflect_law :
    MeasurePreserving reflectSite (stdGaussian Site) (stdGaussian Site) := by
  refine gauss_map reflectSite reflectSite ?_ ?_ ?_
  · let p : Site → Fin 3 → ℝ := fun g => ![-g 0, g 1, g 2]
    have hc : Continuous p := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [p] <;> fun_prop
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hc).measurable
  · intro g t
    simp [PiLp.inner_apply, Real.inner_apply, reflectSite, Fin.sum_univ_three]
    <;> ring
  · intro t
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.real_norm_sq_eq, reflectSite, Fin.sum_univ_three]

private def axis (i : Fin 3) : Site := EuclideanSpace.single i 1

private lemma axis_dot (i : Fin 3) (g : Site) : ⟪g, axis i⟫ = g i := by
  unfold axis
  rw [EuclideanSpace.inner_single_right]
  simp

private lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  unfold axis EuclideanSpace.single
  rw [PiLp.norm_single, norm_one]

private lemma first_ne : ∀ᵐ g ∂stdGaussian Site, g 0 ≠ 0 := by
  have he : (stdGaussian Site).map (fun g : Site => g 0) = gaussianReal 0 1 := by
    have h := dot_law (axis 0)
    simpa only [axis_dot, axis_norm, one_mul, Measure.map_id'] using h
  apply ae_of_ae_map (f := fun g : Site => g 0) (p := fun t : ℝ => t ≠ 0)
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).aemeasurable
  rw [he]
  exact (Measure.ae_ne (volume : Measure ℝ) 0).filter_mono
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le

private def gapValue (a b : ℝ) := max a b - max a 0

private lemma gap_bound (a b : ℝ) : ‖gapValue a b + gapValue (-a) b‖ ≤ 2 * |b| := by
  have h (u : ℝ) : |gapValue u b| ≤ |b| := by
    simpa [gapValue] using abs_max_sub_max_le_max u b u 0
  rw [Real.norm_eq_abs, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h (-a)))

private lemma gap_lim (x b : ℝ) (hx : x ≠ 0) :
    Tendsto (fun J : ℝ => gapValue (x * J) b + gapValue (-(x * J)) b) atTop (𝓝 b) := by
  apply tendsto_const_nhds.congr'
  have ht : Tendsto (fun J : ℝ => |x| * J) atTop atTop :=
    tendsto_id.const_mul_atTop (abs_pos.mpr hx)
  filter_upwards [ht.eventually (eventually_ge_atTop |b|)] with J hJ
  change |b| ≤ |x| * J at hJ
  have h1 := (le_abs_self b).trans hJ
  have h2 := (neg_le_abs b).trans hJ
  have h3 := (abs_nonneg b).trans hJ
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at h1 h2 h3
    simp only [gapValue, max_def]
    grind
  · rw [abs_of_nonpos h, neg_mul] at h1 h2 h3
    simp only [gapValue, max_def]
    grind

private lemma hub_dot (g : Site) (J : ℝ) : ⟪g, hub J⟫ = g 0 * J := by
  simp [PiLp.inner_apply, Real.inner_apply, hub, Fin.sum_univ_three, mul_comm]

private lemma hub_norm {J : ℝ} (hJ : 0 ≤ J) : ‖hub J‖ = J := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hJ]
  simp [EuclideanSpace.real_norm_sq_eq, hub, Fin.sum_univ_three]

private lemma width_limit (r : ℝ) {s : Finset Plane} (hs : s.Nonempty) :
    Tendsto (fun J => width (insert (hub J) (s.image (cloud r))) - J)
      atTop (𝓝 (|r| * width s / 2)) := by
  let B := peak (hs.image (cloud r))
  have hB : Integrable B (stdGaussian Site) := int_peak (hs.image (cloud r))
  have hflip (g : Site) : B (reflectSite g) = B g := by
    unfold B peak
    rw [Finset.sup'_image, Finset.sup'_image]
    have he (x : Plane) : ⟪reflectSite g, cloud r x⟫ = ⟪g, cloud r x⟫ := by
      simp [PiLp.inner_apply, Real.inner_apply, reflectSite, cloud, Fin.sum_univ_three]
    simp only [Function.comp_def, he]
  let d := fun (J : ℝ) (g : Site) => max ⟪g, hub J⟫ (B g) - posProj (hub J) g
  let D := fun (J : ℝ) (g : Site) => d J g + d J (reflectSite g)
  have hmax (J : ℝ) : Integrable (fun g => max ⟪g, hub J⟫ (B g)) (stdGaussian Site) :=
    (int_dot (hub J)).sup hB
  have hd (J : ℝ) : Integrable (d J) (stdGaussian Site) :=
    (hmax J).sub (int_pos (hub J))
  have hD (J : ℝ) : Integrable (D J) (stdGaussian Site) :=
    (hd J).add (reflect_law.integrable_comp_of_integrable (hd J))
  have form (J : ℝ) (g : Site) :
      D J g = gapValue (g 0 * J) (B g) + gapValue (-(g 0 * J)) (B g) := by
    simp only [D, d, posProj, hub_dot, hflip, gapValue,
      show reflectSite g 0 = -g 0 by rfl, neg_mul]
  have lim : Tendsto (fun J => ∫ g, D J g ∂stdGaussian Site) atTop
      (𝓝 (∫ g, B g ∂stdGaussian Site)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := D) (f := B)
      (fun g => 2 * |B g|) (Eventually.of_forall fun J => (hD J).aestronglyMeasurable) ?_
      (hB.abs.const_mul 2) ?_
    · exact Eventually.of_forall fun J => ae_of_all _ fun g => by
        rw [form]
        exact gap_bound _ _
    · filter_upwards [first_ne] with g hg
      simp only [form]
      exact gap_lim _ _ hg
  have lim' : Tendsto (fun J => avg (D J)) atTop (𝓝 (avg B)) :=
    lim.const_mul (Real.sqrt (2 * Real.pi))
  have hval (J : ℝ) (hJ : 0 ≤ J) :
      avg (d J) = width (insert (hub J) (s.image (cloud r))) - J := by
    have he : peak (Finset.insert_nonempty (hub J) (s.image (cloud r))) =
        fun g => max ⟪g, hub J⟫ (B g) :=
      funext (peak_insert (hub J) (hs.image (cloud r)))
    unfold d
    rw [width_eq (Finset.insert_nonempty (hub J) (s.image (cloud r))), he,
      avg_sub (hmax J) (int_pos (hub J)), avg_pos, hub_norm hJ]
  have hb : avg B = |r| * width s :=
    (width_eq (hs.image (cloud r))).symm.trans (width_image r s)
  rw [← hb]
  apply (lim'.div_const 2).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with J hJ
  change avg (fun g => d J g + d J (reflectSite g)) / 2 =
    width (insert (hub J) (s.image (cloud r))) - J
  rw [avg_flip reflect_law (hd J), hval J hJ]
  ring

private lemma width_bound {s : Finset Site} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R) : width s ≤ 10 * R := by
  obtain rfl | h := s.eq_empty_or_nonempty
  · simpa [width] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hR)
  let f : Fin 3 → Site → ℝ := fun i g => |⟪g, axis i⟫|
  have hf (i : Fin 3) : Integrable (f i) (stdGaussian Site) := (int_dot (axis i)).abs
  have hsum : Integrable (fun g => ∑ i, f i g) (stdGaussian Site) :=
    integrable_finsetSum (f := f) Finset.univ (fun i _ => hf i)
  have hav : avg (fun g => ∑ i, f i g) = 6 := by
    unfold avg
    rw [integral_finsetSum (f := f) Finset.univ (fun i _ => hf i), Finset.mul_sum]
    change ∑ i, avg (f i) = 6
    have hi (i : Fin 3) : avg (f i) = 2 := by
      unfold f
      rw [avg_abs, axis_norm, mul_one]
    norm_num [hi, Fin.sum_univ_three]
  rw [width_eq h]
  calc
    _ ≤ avg (fun g => R * ∑ i, f i g) := by
      refine avg_mono (int_peak h) (hsum.const_mul R) fun g => ?_
      refine Finset.sup'_le h (fun x => ⟪g, x⟫) fun x hx => ?_
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hx' : |x i| ≤ R := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans (hs x hx)
      have he : f i g = |g i| := congrArg abs (axis_dot i g)
      rw [he, Real.inner_apply, mul_comm R]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx' (abs_nonneg _))
    _ ≤ 10 * R := by rw [avg_mul R (fun g => ∑ i, f i g), hav]; linarith

private lemma noPrice {K : Type} [Field K] {C : Tariff K} (P : Price E C) : False := by
  let L : Layout E Unit := ⟨{0}, fun _ _ _ => False⟩
  let T : Fin 2 → Unit → K := ![fun _ => 1, fun _ => -1]
  have hb : IsBlock {0} L T := by
    intro i j hij x y hx hy
    exact ⟨0, Finset.mem_singleton_self _, id⟩
  have hsum : ∑ i, T i = 0 := by
    funext x
    simp [Fin.sum_univ_two, T]
  have hn : ∃ i, P.val L (T i) ≠ ⊥ := by
    refine ⟨0, fun h => ?_⟩
    have hz : T 0 = 0 := P.val_eq_bot.mp h
    have hc : (1 : K) = 0 := congrFun hz ()
    exact one_ne_zero hc
  have hz : P.val L (∑ i, T i) = ⊥ := P.val_eq_bot.mpr hsum
  have h := P.direct (s := {0}) (L := L) (T := T)
    (Finset.singleton_nonempty 0) (by exact Finset.Subset.refl _) hb
  rw [hz, soft, dite_eq_left hn] at h
  exact WithBot.coe_ne_bot h.symm

private lemma scores : ScoreAPI := by
  constructor <;> intro E _ _ _ K _ C P <;> exact (noPrice P).elim

private lemma getsRules : GetsAPI := by
  constructor
  · intro K R _ _ C r s g h c H a b
    exact ⟨H.1, H.2.1, fun P => (noPrice P).elim⟩
  · intro K R D _ _ _ C r s g h g' h' c d H H'
    exact ⟨Finset.union_subset H.1 H'.1, Finset.union_subset H.2.1 H'.2.1,
      fun P => (noPrice P).elim⟩

private lemma volumes : VolAPI := by
  constructor
  · intro K R _ _ C P
    exact (noPrice P).elim
  · intro K R D _ _ _ _ _ C P
    exact (noPrice P).elim
  · intro K R _ _ _ C P
    exact (noPrice P).elim

private lemma strips : StripAPI := by
  constructor
  intro K R _ _ C P
  exact (noPrice P).elim

end WidthProof

open WidthProof

theorem Conjectures.Bsd.ClosureHwTWidthScoreVol : (Conjectures.Bsd.HwCoreMega.Targets.TWidthScoreVolTarget) := by
  exact ⟨⟨⟨width_pos, width_subset, width_zero, width_two⟩, width_image, width_limit,
    width_three, width_bound⟩, scores, getsRules, volumes, strips⟩
