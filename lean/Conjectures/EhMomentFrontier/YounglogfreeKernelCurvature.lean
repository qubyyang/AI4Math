import Mathlib

open Filter Set
open scoped Topology

private theorem kernel_pos_of_deriv {f d : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (d y) y) (hzero : f 0 = 0)
    (hd : ∀ y > 0, 0 < d y) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hm : StrictMonoOn f (Ici (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (by
        intro y hy
        rw [interior_Ici] at hy
        rw [(hf y).deriv]
        exact hd y hy)
  have h0 : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  have hx' : x ∈ Ici (0 : ℝ) := mem_Ici.mpr hx.le
  simpa only [hzero] using hm h0 hx' hx

private theorem kernel_hyperbolic {x : ℝ} (hx : 0 < x) :
    x ^ 3 * Real.cosh x < Real.sinh x ^ 3 := by
  let J := fun y : ℝ => y * Real.cosh y - Real.sinh y
  have hJ (y : ℝ) : HasDerivAt J (y * Real.sinh y) y := by
    refine (((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub
      (Real.hasDerivAt_sinh y)).congr_deriv ?_
    dsimp [id]
    ring
  have jpos (y : ℝ) (hy : 0 < y) : 0 < J y :=
    kernel_pos_of_deriv hJ (by simp [J])
      (fun z hz => mul_pos hz (Real.sinh_pos_iff.mpr hz)) hy
  let H := fun y : ℝ => y * (3 + 2 * Real.sinh y ^ 2) - 3 * Real.sinh y * Real.cosh y
  have hH (y : ℝ) : HasDerivAt H (4 * Real.sinh y * J y) y := by
    refine (((hasDerivAt_id y).mul
      ((((Real.hasDerivAt_sinh y).pow 2).const_mul 2).const_add 3)).sub
      (((Real.hasDerivAt_sinh y).const_mul 3).mul (Real.hasDerivAt_cosh y))).congr_deriv ?_
    norm_num [J, id]
    linear_combination -3 * Real.cosh_sq_sub_sinh_sq y
  have hpos (y : ℝ) (hy : 0 < y) : 0 < H y :=
    kernel_pos_of_deriv hH (by simp [H])
      (fun z hz => mul_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hz)) (jpos z hz)) hy
  let R := fun y : ℝ => Real.sinh y ^ 3 / (y ^ 3 * Real.cosh y)
  have hR (y : ℝ) (hy : 0 < y) :
      HasDerivAt R (Real.sinh y ^ 2 * y ^ 2 * H y / (y ^ 3 * Real.cosh y) ^ 2) y := by
    have hden : y ^ 3 * Real.cosh y ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hy.ne') (Real.cosh_pos y).ne'
    refine (((Real.hasDerivAt_sinh y).pow 3).div
      (((hasDerivAt_id y).pow 3).mul (Real.hasDerivAt_cosh y))
      hden).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    refine congrArg (fun a : ℝ => a / (y ^ 3 * Real.cosh y) ^ 2) ?_
    norm_num [H]
    linear_combination (3 * y ^ 3 * Real.sinh y ^ 2) * Real.cosh_sq_sub_sinh_sq y
  have hmono : StrictMonoOn R (Ioi (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun y hy => (hR y hy).continuousAt.continuousWithinAt) (by
        intro y hy
        rw [isOpen_Ioi.interior_eq] at hy
        have hy' : 0 < y := hy
        have hs := Real.sinh_pos_iff.mpr hy'
        have hc := Real.cosh_pos y
        rw [(hR y hy').deriv]
        exact div_pos (mul_pos (mul_pos (pow_pos hs _) (pow_pos hy' _)) (hpos y hy'))
          (pow_pos (mul_pos (pow_pos hy' _) hc) _))
  have hslope : Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [slope_fun_def_field, Real.sinh_zero, Real.cosh_zero, sub_zero] using
      (Real.hasDerivAt_sinh 0).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hcosh : Tendsto Real.cosh (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have ht : Tendsto Real.cosh (𝓝[>] (0 : ℝ)) (𝓝 (Real.cosh 0)) :=
      (Real.hasDerivAt_cosh 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.cosh_zero] using ht
  have hlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hr : (fun y : ℝ => (Real.sinh y / y) ^ 3) / Real.cosh = R := by
      funext y
      change (Real.sinh y / y) ^ 3 / Real.cosh y = _
      rw [div_pow, div_div]
    simpa only [hr, one_pow, div_one] using (hslope.pow 3).div hcosh one_ne_zero
  have hhalf : 0 < x / 2 := div_pos hx (by norm_num)
  have hhalfmem : x / 2 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hhalf
  have hxmem : x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hx
  have hle : 1 ≤ R (x / 2) := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hhalf)] with y hy hy'
    exact (hmono hy hhalfmem (mem_Iio.mp hy')).le
  have hlt : 1 < R x := hle.trans_lt (hmono hhalfmem hxmem (half_lt_self_iff.mpr hx))
  simpa only [one_mul] using
    (lt_div_iff₀ (mul_pos (pow_pos hx _) (Real.cosh_pos x))).mp hlt

theorem Conjectures.EhMomentFrontier.YounglogfreeKernelCurvature : (∀ x : ℝ, 0 < x →
  let G := fun s : ℝ => 1/(2*s) - Real.pi/(Real.exp (2*Real.pi*s)-1)
  0 < deriv (deriv G) x ∧
  x^3 * deriv (deriv G) x =
    1 - (Real.pi*x)^3 * Real.cosh (Real.pi*x) / Real.sinh (Real.pi*x)^3) := by
  intro x hx G
  let c : ℝ := 2 * Real.pi
  let E := fun y : ℝ => Real.exp (c * y)
  let F := fun y : ℝ => -(1 : ℝ) / (2 * y ^ 2) + (Real.pi * c) * E y / (E y - 1) ^ 2
  have hcpos : 0 < c := mul_pos (by norm_num) Real.pi_pos
  have hden (y : ℝ) (hy : 0 < y) : E y - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hcpos hy))).ne'
  have hE (y : ℝ) : HasDerivAt E (E y * c) y :=
    (hasDerivAt_const_mul c).exp
  have hD (y : ℝ) : HasDerivAt (fun t => E t - 1) (E y * c) y :=
    (hE y).sub_const 1
  have first (y : ℝ) (hy : 0 < y) : deriv G y = F y := by
    have hyden : (2 : ℝ) * y ≠ 0 := mul_ne_zero (by norm_num) hy.ne'
    have hd : HasDerivAt G (F y) y := by
      refine (((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_const_mul 2)
        hyden).sub
        ((hasDerivAt_const y Real.pi).div (hD y) (hden y hy))).congr_deriv ?_
      dsimp only [F]
      field_simp [hy.ne', hden y hy] <;> ring
    exact hd.deriv
  have heq : deriv G =ᶠ[𝓝 x] F := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact first y hy
  have second : deriv (deriv G) x =
      1 / x ^ 3 - Real.pi * c ^ 2 * E x * (E x + 1) / (E x - 1) ^ 3 := by
    rw [heq.deriv_eq]
    apply HasDerivAt.deriv
    have hxden : (2 : ℝ) * x ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hx.ne')
    have hEden : (E x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (hden x hx)
    refine (((hasDerivAt_const x (-1 : ℝ)).div (((hasDerivAt_id x).pow 2).const_mul 2)
      hxden).add
        (((hE x).const_mul (Real.pi * c)).div ((hD x).pow 2)
          hEden)).congr_deriv ?_
    norm_num [id] <;> field_simp [hx.ne', hden x hx] <;> ring
  let z := Real.pi * x
  have hz : 0 < z := mul_pos Real.pi_pos hx
  have he : E x = Real.exp z * Real.exp z := by
    change Real.exp (c * x) = _
    rw [show c * x = z + z by dsimp [c, z]; ring, Real.exp_add]
  have hexp : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  have hs : Real.sinh z = (E x - 1) / (2 * Real.exp z) := by
    rw [Real.sinh_eq, Real.exp_neg, he]
    field_simp [hexp] <;> ring
  have hcos : Real.cosh z = (E x + 1) / (2 * Real.exp z) := by
    rw [Real.cosh_eq, Real.exp_neg, he]
    field_simp [hexp] <;> ring
  have hratio : z ^ 3 * Real.cosh z / Real.sinh z ^ 3 =
      x ^ 3 * (Real.pi * c ^ 2 * E x * (E x + 1) / (E x - 1) ^ 3) := by
    rw [hs, hcos]
    field_simp [hexp, hden x hx] <;> simp only [he, z, c] <;> ring
  have hid : x ^ 3 * deriv (deriv G) x =
      1 - z ^ 3 * Real.cosh z / Real.sinh z ^ 3 := by
    rw [second, hratio]
    field_simp [hx.ne', hden x hx] <;> ring
  have hcurv : 0 < x ^ 3 * deriv (deriv G) x := by
    rw [hid]
    exact sub_pos.mpr ((div_lt_one (pow_pos (Real.sinh_pos_iff.mpr hz) 3)).mpr
      (kernel_hyperbolic hz))
  exact ⟨pos_of_mul_pos_right hcurv (pow_nonneg hx.le 3), hid⟩
