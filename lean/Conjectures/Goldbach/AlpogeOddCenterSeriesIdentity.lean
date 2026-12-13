import Mathlib.NumberTheory.LSeries.DirichletContinuation

open scoped BigOperators Topology
open Set Filter

private noncomputable def oddBlock (d a k : ℕ) (s : ℂ) : ℂ :=
  ((k * d + a : ℕ) : ℂ) ^ (-s) - ((k * d + (d - a) : ℕ) : ℂ) ^ (-s)

-- Estimate the difference using a derivative bound on the real interval.
private lemma norm_oddBlock_le {d a : ℕ} (ha : 1 ≤ a) (had : 2 * a < d)
    {σ : ℝ} (hσ : 0 < σ) {s : ℂ} (hs : σ ≤ s.re) (k : ℕ) :
    ‖oddBlock d a k s‖ ≤ (‖s‖ * d) * ((k : ℝ) + 1) ^ (-σ - 1) := by
  let x : ℝ := (k * d + a : ℕ)
  let y : ℝ := (k * d + (d - a) : ℕ)
  let u : ℝ := (k : ℝ) + 1
  have hux : u ≤ x := by
    dsimp [u, x]
    exact_mod_cast (show k + 1 ≤ k * d + a from
      Nat.add_le_add (Nat.le_mul_of_pos_right k (by omega)) ha)
  have hu : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hxy : x ≤ y := by
    dsimp [x, y]
    exact_mod_cast (show k * d + a ≤ k * d + (d - a) from Nat.add_le_add_left (by omega) _)
  have hlen : y - x ≤ (d : ℝ) := by
    apply sub_le_iff_le_add.mpr
    dsimp [x, y]
    exact_mod_cast (show k * d + (d - a) ≤ d + (k * d + a) from by omega)
  have hs0 : -s ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have htpos : ∀ t ∈ Icc x y, 0 < t :=
    fun t ht => (zero_lt_one.trans_le hu).trans_le (hux.trans ht.1)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (f' := fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
    (C := ‖s‖ * u ^ (-σ - 1))
    (fun t ht => (hasDerivAt_ofReal_cpow_const (htpos t ht).ne' hs0).hasDerivWithinAt)
    (by
      intro t ht
      have hut := hux.trans ht.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos
        (htpos t (Ico_subset_Icc_self ht))]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (hu.trans hut) (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hu) hut (by linarith)))
    y ⟨hxy, le_rfl⟩
  calc
    ‖oddBlock d a k s‖ ≤ (‖s‖ * u ^ (-σ - 1)) * (y - x) := by
      simpa only [oddBlock, x, y, Complex.ofReal_natCast, norm_sub_rev] using hmv
    _ ≤ (‖s‖ * u ^ (-σ - 1)) * d := by
      exact mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = _ := by dsimp [u]; ring

private lemma oddBlock_majorant_summable {σ : ℝ} (hσ : 0 < σ) (C : ℝ) :
    Summable (fun k : ℕ => C * ((k : ℝ) + 1) ^ (-σ - 1)) := by
  apply Summable.mul_left
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-σ - 1)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))

private lemma summable_oddBlock {d a : ℕ} (ha : 1 ≤ a) (had : 2 * a < d)
    {s : ℂ} (hs : 0 < s.re) : Summable (fun k : ℕ => oddBlock d a k s) :=
  (oddBlock_majorant_summable hs (‖s‖ * d)).of_norm_bounded
    (norm_oddBlock_le ha had hs le_rfl)

private lemma differentiableOn_oddBlock_tsum {d a : ℕ} (ha : 1 ≤ a) (had : 2 * a < d) :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k, oddBlock d a k s) {s | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let σ := s.re / 2
  let U : Set ℂ := {z | σ < z.re} ∩ {z | ‖z‖ < ‖s‖ + 1}
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨show σ < s.re by dsimp [σ]; linarith, show ‖s‖ < ‖s‖ + 1 by linarith⟩
  -- The summable majorant gives uniform convergence on U, a neighborhood of s.
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => ∑' k, oddBlock d a k z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (oddBlock_majorant_summable hσ ((‖s‖ + 1) * d)) (fun k z _ => ?_) hU ?_
    · have hpow (n : ℕ) (hn : n ≠ 0) :
          DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) z :=
        (differentiableAt_id (𝕜 := ℂ) (x := z)).neg.const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr hn))
      exact ((hpow _ (by omega)).sub (hpow _ (by omega))).differentiableWithinAt
    · intro k z hz
      refine (norm_oddBlock_le ha had hσ hz.1.le k).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show ‖z‖ ≤ ‖s‖ + 1 from hz.2.le) (by positivity))
        (by positivity)
  exact ((hdiff s hsU).differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

private lemma oddCharacter_zero {d : ℕ} (χ : DirichletCharacter ℂ d) (hχ : χ.Odd) :
    χ (0 : ZMod d) = 0 := by
  have h := DirichletCharacter.Odd.eval_neg χ (0 : ZMod d) hχ
  simp only [neg_zero] at h
  linear_combination h / 2

private lemma sum_odd_residues {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ.Odd) (f : ℕ → ℂ) :
    ∑ a ∈ Finset.range d, χ (a : ZMod d) * f a =
      ∑ a ∈ (Finset.Ico 1 d).filter (fun a => 2 * a < d),
        χ (a : ZMod d) * (f a - f (d - a)) := by
  classical
  have hneg (a : ℕ) (ha : a ≤ d) : χ ((d - a : ℕ) : ZMod d) = -χ (a : ZMod d) := by
    rw [Nat.cast_sub ha]
    simpa using DirichletCharacter.Odd.eval_neg χ (a : ZMod d) hχ
  have hzero := oddCharacter_zero χ hχ
  let lower := (Finset.Ico 1 d).filter (fun a => 2 * a < d)
  let upper := (Finset.Ico 1 d).filter (fun a => d < 2 * a)
  have hsplit : (Finset.range d).filter (fun a => 1 ≤ a ∧ 2 * a < d) = lower := by
    ext a
    simp only [lower, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    omega
  have hupper :
      ∑ a ∈ (Finset.range d).filter (fun a => ¬(1 ≤ a ∧ 2 * a < d)),
          χ (a : ZMod d) * f a = ∑ a ∈ upper, χ (a : ZMod d) * f a := by
    symm
    apply Finset.sum_subset
    · intro a ha
      simp only [upper, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ha ⊢
      omega
    · intro a ha hau
      simp only [upper, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ha hau
      by_cases haz : a = 0
      · simp [haz, hzero]
      · have hmid : d - a = a := by omega
        have h := hneg a (by omega)
        rw [hmid] at h
        have hz : χ (a : ZMod d) = 0 := by linear_combination h / 2
        simp [hz]
  have hpair : ∑ a ∈ upper, χ (a : ZMod d) * f a =
      ∑ a ∈ lower, χ (a : ZMod d) * (-f (d - a)) := by
    refine Finset.sum_nbij' (fun a => d - a) (fun a => d - a) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro a ha
      simp only [upper, lower, Finset.mem_filter, Finset.mem_Ico] at ha
    · simp only [lower, Finset.mem_filter, Finset.mem_Ico]
      omega
    · simp only [upper, Finset.mem_filter, Finset.mem_Ico]
      omega
    · omega
    · omega
    · rw [show d - (d - a) = a by omega, hneg a (by omega)]
      ring
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range d) (fun a => 1 ≤ a ∧ 2 * a < d),
    hsplit, hupper, hpair, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

private noncomputable def oddPairedSeries {d : ℕ} (χ : DirichletCharacter ℂ d) (s : ℂ) : ℂ :=
  ∑ a ∈ (Finset.Ico 1 d).filter (fun a => 2 * a < d),
    χ (a : ZMod d) * ∑' k, oddBlock d a k s

private lemma LFunction_eq_oddPairedSeries {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hχ : χ.Odd) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = oddPairedSeries χ s := by
  have hzero := oddCharacter_zero χ hχ
  let f := LSeries.term (fun n : ℕ => χ (n : ZMod d)) s
  let e := (Nat.divModEquiv d).symm
  have hf : Summable f := ZMod.LSeriesSummable_of_one_lt_re χ hs
  have hblock (k a : ℕ) :
      f (k * d + a) = χ (a : ZMod d) * ((k * d + a : ℕ) : ℂ) ^ (-s) := by
    rw [show f = LSeries.term (fun n : ℕ => χ (n : ZMod d)) s from rfl,
      LSeries.term_def₀ (by simpa using hzero)]
    simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, mul_zero, zero_add]
  calc
    χ.LFunction s = ∑' n, f n := χ.LFunction_eq_LSeries hs
    _ = ∑' p : ℕ × Fin d, f (e p) := (e.tsum_eq f).symm
    _ = ∑' k : ℕ, ∑' a : Fin d, f (e (k, a)) := (hf.comp_injective e.injective).tsum_prod
    _ = ∑' k : ℕ, ∑ a ∈ Finset.range d,
          χ (a : ZMod d) * ((k * d + a : ℕ) : ℂ) ^ (-s) := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      simp only [e, Nat.divModEquiv_symm_apply, hblock]
      exact Fin.sum_univ_eq_sum_range
        (fun a : ℕ => χ (a : ZMod d) * ((k * d + a : ℕ) : ℂ) ^ (-s)) d
    _ = ∑' k : ℕ, ∑ a ∈ (Finset.Ico 1 d).filter (fun a => 2 * a < d),
          χ (a : ZMod d) * oddBlock d a k s := by
      exact tsum_congr fun k => sum_odd_residues χ hχ _
    _ = oddPairedSeries χ s := by
      rw [oddPairedSeries, Summable.tsum_finsetSum]
      · simp only [tsum_mul_left]
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha
        exact (summable_oddBlock ha.1.1 ha.2 (by linarith)).mul_left _

private lemma LFunction_eq_oddPairedSeries_of_pos {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (hχ : χ.Odd) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = oddPairedSeries χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hne : χ ≠ 1 := by
    rintro rfl
    exact DirichletCharacter.Odd.not_even _ hχ DirichletCharacter.even_one
  have hf : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hne).differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (oddPairedSeries χ) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    unfold oddPairedSeries
    apply DifferentiableOn.fun_sum
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha
    exact (differentiableOn_oddBlock_tsum ha.1.1 ha.2).const_mul _
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (2 : ℂ)) ?_ ?_ hs
  · change 0 < (2 : ℂ).re
    norm_num
  · have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 1 < (2 : ℂ).re by norm_num)
    filter_upwards [hV] with z hz
    exact LFunction_eq_oddPairedSeries χ hχ hz

private lemma nat_cpow_neg_half (n : ℕ) :
    (n : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt (n : ℝ))⁻¹ : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n)]
  rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  rfl

theorem Conjectures.Goldbach.AlpogeOddCenterSeriesIdentity : (by
  classical
  exact
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    ∀ d : ℕ, ∀ inst : NeZero d, ∀ χ : DirichletCharacter ℂ d,
      χ (-1 : ZMod d) = -1 →
      @DirichletCharacter.LFunction d inst χ (1/2 : ℂ) =
        ∑ a ∈ (Finset.Ico 1 d).filter (fun a => 2*a < d),
          χ (a : ZMod d) * ((∑' k : ℕ, delta d k a : ℝ) : ℂ)) := by
  intro delta d inst χ hχ
  rw [LFunction_eq_oddPairedSeries_of_pos χ hχ (by norm_num : 0 < (1 / 2 : ℂ).re),
    oddPairedSeries]
  refine Finset.sum_congr rfl fun a _ => congrArg (χ (a : ZMod d) * ·) ?_
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => by simp only [oddBlock, nat_cpow_neg_half, delta, Complex.ofReal_sub]
