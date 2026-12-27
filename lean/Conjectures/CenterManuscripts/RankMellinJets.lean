import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Tactic

open Filter Set MeasureTheory Asymptotics
open scoped Topology

-- The folding argument is the one in Taoyu Zhu, H10 over Q, v7.2, Proposition 3.2(2).
theorem Conjectures.CenterManuscripts.RankMellinJets : (by
  classical
  exact let A := ℚ × ℚ × ℚ × ℚ × ℚ; let W := fun a : A => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); let B := fun (b : ℕ → ℤ) => ∀ n : ℕ, 0 < n → |b n| ≤ (n : ℤ)^2; let v := fun (N n : ℕ) (t : ℝ) => Real.exp (-(2 * Real.pi / Real.sqrt (N : ℝ)) * (n : ℝ) * t); let F := fun (N : ℕ) (b : ℕ → ℤ) (t : ℝ) => ∑' n : ℕ, (b (n+1) : ℝ) * v N (n+1) t; let FE := fun (N : ℕ) (w : Bool) (b : ℕ → ℤ) => ∀ t : ℝ, 0 < t → F N b (1/t) = (if w then (1 : ℝ) else -1) * t^2 * F N b t; let I := fun (N j : ℕ) (b : ℕ → ℤ) => ∫ t in Set.Ioi (1 : ℝ), F N b t * Real.log t ^ j; ∀ a : A, ∀ [h : (W a).IsElliptic], let b := fun n => (W a).LFunction n; ∀ (N : ℕ) (w : Bool) (L : ℂ → ℂ), 0 < N → B b → FE N w b → Differentiable ℂ L → (∀ s : ℂ, 3 / 2 < s.re → L s = (W a).LSeries s) → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧ g 1 ≠ 0 ∧ ∀ j : ℕ, iteratedDeriv j (fun z => g z * L z) 1 = ((1 + (-1 : ℝ)^j * (if w then 1 else -1)) * I N j b : ℝ)) := by
  classical
  intro A W B v F FE I a h b N w L hN hB hFE hL hLseries
  let c : ℝ := 2 * Real.pi / Real.sqrt (N : ℝ)
  have hc : 0 < c := div_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.sqrt_pos.2 (by exact_mod_cast hN))
  let e : ℝ := if w then 1 else -1
  let q (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)
  have hq (n : ℕ) : 1 ≤ q n := by
    dsimp [q]
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hqpos (n : ℕ) : 0 < q n := zero_lt_one.trans_le (hq n)
  let T (n : ℕ) (t : ℝ) : ℝ := (b (n + 1) : ℝ) * Real.exp (-c * q n * t)
  let U (d : ℝ) (n : ℕ) : ℝ := q n ^ 2 * Real.exp (-(c * d) * q n)
  let f (t : ℝ) : ℂ := (F N b t : ℝ)
  have hb (n : ℕ) : ‖(b (n + 1) : ℝ)‖ ≤ q n ^ 2 := by
    rw [Real.norm_eq_abs]
    dsimp [q]
    exact_mod_cast hB (n + 1) (by omega)
  have hU (d : ℝ) (hd : 0 < d) : Summable (U d) := by
    exact (summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul 2 (mul_pos hc hd))
  have hT (d t : ℝ) (hdt : d ≤ t) (n : ℕ) : ‖T n t‖ ≤ U d n := by
    dsimp only [T, U]
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
    apply mul_le_mul (hb n) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (sq_nonneg _)
    have hl := mul_le_mul_of_nonneg_left hdt (mul_nonneg hc.le (hqpos n).le)
    linarith
  have hsum (t : ℝ) (ht : 0 < t) : HasSum (fun n ↦ T n t) (F N b t) :=
    ((hU t ht).of_norm_bounded (hT t t le_rfl)).hasSum
  have hfc : ContinuousOn f (Ioi 0) := by
    have hcont (t : ℝ) (ht : 0 < t) : ContinuousAt (F N b) t := by
      have hh : ContinuousOn (F N b) (Ioi (t / 2)) :=
        continuousOn_tsum (fun n ↦ (show Continuous (T n) by
          dsimp [T]
          fun_prop).continuousOn) (hU (t / 2) (by linarith))
          (fun n x hx ↦ hT (t / 2) x (le_of_lt hx) n)
      have ht' : t ∈ Ioi (t / 2) := by
        change t / 2 < t
        linarith
      exact (hh t ht').continuousAt (isOpen_Ioi.mem_nhds ht')
    exact continuousOn_of_forall_continuousAt fun t ht ↦
      Complex.continuous_ofReal.continuousAt.comp (hcont t ht)
  have hdec : f =O[atTop] (fun t ↦ Real.exp (-(c / 2) * t)) := by
    refine IsBigO.of_bound (∑' n, U (1 / 2) n) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hbound (n : ℕ) : ‖T n t‖ ≤ U (1 / 2) n * Real.exp (-(c / 2) * t) := by
      dsimp only [T, U]
      rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp, mul_assoc (q n ^ 2),
        ← Real.exp_add]
      apply mul_le_mul (hb n) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (sq_nonneg _)
      have hqt : (q n + t) / 2 ≤ q n * t := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hq n)) (sub_nonneg.mpr ht.le), hq n, ht]
      have hh := mul_le_mul_of_nonneg_left hqt hc.le
      linarith only [hh]
    have hu := (hU (1 / 2) (by norm_num)).mul_right (Real.exp (-(c / 2) * t))
    have hn : Summable (fun n ↦ ‖T n t‖) :=
      hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    change ‖((∑' n, T n t : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    simpa only [tsum_mul_right] using hn.tsum_le_tsum hbound hu
  let K (j : ℕ) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator
    (fun t ↦ (Real.log t : ℂ) ^ j * f t)
  let H (j : ℕ) := mellin (K j)
  have hstep (j : ℕ) : (fun t ↦ Real.log t • K j t) = K (j + 1) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [K, indicator_of_mem ht, Complex.real_smul, pow_succ]
      ring
    · simp [K, indicator_of_notMem ht]
  have hKi (j : ℕ) : LocallyIntegrableOn (K j) (Ioi 0) := by
    have hl : ContinuousOn (fun t : ℝ ↦ (Real.log t : ℂ)) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')
    have hi : LocallyIntegrableOn (fun t : ℝ ↦ (Real.log t : ℂ) ^ j * f t)
        (Ioi 0) volume :=
      ((hl.pow j).mul hfc).locallyIntegrableOn measurableSet_Ioi
    intro t ht
    obtain ⟨s, hs, hsi⟩ := hi t ht
    exact ⟨s, hs, hsi.indicator measurableSet_Ioi⟩
  have hKtop (j : ℕ) (r : ℝ) : K j =O[atTop] (fun t : ℝ ↦ t ^ r) := by
    induction j generalizing r with
    | zero =>
      refine (hdec.trans (isLittleO_exp_neg_mul_rpow_atTop
        (show 0 < c / 2 by linarith) r).isBigO).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      simp [K, show t ∈ Ioi (1 : ℝ) from ht]
    | succ j ih =>
      have hh := isBigO_rpow_top_log_smul (a := 1 - r) (b := -r)
        (by linarith) (ih (-(1 - r)))
      simpa only [hstep j, neg_neg] using hh
  have hKzero (j : ℕ) (r : ℝ) : K j =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ r) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with t ht
    simp [K, show t ∉ Ioi (1 : ℝ) from not_lt_of_ge ht.le]
  have hHconv (j : ℕ) (s : ℂ) : MellinConvergent (K j) s :=
    mellinConvergent_of_isBigO_rpow (hKi j) (hKtop j (-(s.re + 1))) (lt_add_one _)
      (hKzero j (-(s.re - 1))) (sub_lt_self _ zero_lt_one)
  have hHd (j : ℕ) (s : ℂ) : HasDerivAt (H j) (H (j + 1) s) s := by
    have hh := (mellin_hasDerivAt_of_isBigO_rpow (hKi j) (hKtop j (-(s.re + 1)))
      (lt_add_one _) (hKzero j (-(s.re - 1))) (sub_lt_self _ zero_lt_one)).2
    simpa only [H, hstep j] using hh
  let J (j : ℕ) (s : ℂ) := H j s + (e : ℂ) * (-1 : ℂ) ^ j * H j (2 - s)
  have hJd (j : ℕ) (s : ℂ) : HasDerivAt (J j) (J (j + 1) s) s := by
    have hsub : HasDerivAt (fun z : ℂ ↦ 2 - z) (-1) s :=
      (hasDerivAt_id' s).const_sub 2
    have hd : HasDerivAt (fun z : ℂ ↦ H j (2 - z)) (H (j + 1) (2 - s) * (-1)) s :=
      (hHd j (2 - s)).comp s hsub
    have hh := (hHd j s).add (hd.const_mul ((e : ℂ) * (-1 : ℂ) ^ j))
    have he : H (j + 1) s + (e : ℂ) * (-1 : ℂ) ^ j * (H (j + 1) (2 - s) * (-1)) =
        J (j + 1) s := by
      simp only [J, pow_succ]
      ring
    rw [← he]
    exact hh
  have hJiter (j : ℕ) : iteratedDeriv j (J 0) = J j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun s ↦ (hJd j s).deriv
  let R (t : ℝ) : ℂ := (e : ℂ) • ((t : ℂ) ^ (-2 : ℂ) • K 0 t⁻¹)
  have hfold (s : ℂ) : mellin f s = J 0 s := by
    have harg : -(s + (-2 : ℂ)) = 2 - s := by ring
    have hinv : MellinConvergent (fun t : ℝ ↦ K 0 t⁻¹) (s + (-2 : ℂ)) := by
      have hh := MellinConvergent.comp_rpow (f := K 0) (s := s + (-2 : ℂ))
        (by norm_num : (-1 : ℝ) ≠ 0)
      simp only [Real.rpow_neg_one, Complex.ofReal_neg, Complex.ofReal_one, div_neg,
        div_one, harg] at hh
      exact hh.mpr (hHconv 0 (2 - s))
    have hRc : MellinConvergent R s :=
      (MellinConvergent.cpow_smul.mpr hinv).const_smul (e : ℂ)
    have hRm : mellin R s = (e : ℂ) * H 0 (2 - s) := by
      dsimp only [R, H]
      rw [mellin_const_smul, mellin_cpow_smul, mellin_comp_inv, harg, smul_eq_mul]
    have hsplit (t : ℝ) (ht : 0 < t) (ht₁ : t ≠ 1) : f t = K 0 t + R t := by
      rcases lt_or_gt_of_ne ht₁ with hlt | hgt
      · have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).2 hlt
        have hh : F N b t = e * (t⁻¹)^2 * F N b t⁻¹ := by
          have heq := hFE t⁻¹ (inv_pos.mpr ht)
          change F N b (1 / t⁻¹) = e * (t⁻¹)^2 * F N b t⁻¹ at heq
          simpa only [one_div, inv_inv] using heq
        have hpow : (t : ℂ) ^ (-2 : ℂ) = (((t⁻¹)^2 : ℝ) : ℂ) := by
          rw [Complex.cpow_neg, Complex.cpow_two, ← inv_pow, Complex.ofReal_pow, Complex.ofReal_inv]
        simp only [K, R, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt_of_ge hlt.le),
          indicator_of_mem (show t⁻¹ ∈ Ioi (1 : ℝ) from hi), pow_zero, one_mul,
          zero_add, smul_eq_mul, hpow]
        simpa only [f, Complex.ofReal_mul, mul_assoc] using congrArg Complex.ofReal hh
      · have hi : t⁻¹ ≤ 1 := (inv_le_one₀ ht).2 hgt.le
        simp [K, R, show t ∈ Ioi (1 : ℝ) from hgt,
          show t⁻¹ ∉ Ioi (1 : ℝ) from not_lt_of_ge hi]
    calc
      mellin f s = mellin (fun t ↦ K 0 t + R t) s := by
        unfold mellin
        refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
        have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 :=
          (compl_mem_ae_iff (s := ({1} : Set ℝ))).mpr (by simp)
        filter_upwards [hne] with t ht₁
        intro ht
        rw [hsplit t ht ht₁]
      _ = J 0 s := by
        rw [(hasMellin_add (hHconv 0 s) hRc).2, hRm]
        simp [J, H]
  let g (s : ℂ) := Complex.Gamma s / (c : ℂ) ^ s
  have hcn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hgd (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ g s := by
    apply (Complex.differentiableAt_Gamma s ?_).div
      (differentiableAt_id.const_cpow (Or.inl hcn)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hcn))
    intro n heq
    have hn := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.natCast_re] at hn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hopen : IsOpen {z : ℂ | 0 < z.re} :=
    Complex.continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hgon : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (hgd z hz).differentiableWithinAt
  have hag : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} := hgon.analyticOnNhd hopen
  have hright (s : ℂ) (hs : 3 < s.re) : g s * L s = J 0 s := by
    let a₀ (n : ℕ) : ℂ := ((b (n + 1) : ℝ) : ℂ)
    have hnorm (n : ℕ) : ‖a₀ n‖ ≤ q n ^ 2 := by simpa [a₀] using hb n
    have hqsum : Summable (fun n ↦ q n ^ (2 - s.re)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
    have hbound (n : ℕ) : ‖a₀ n‖ / q n ^ s.re ≤ q n ^ (2 - s.re) := by
      rw [Real.rpow_sub (hqpos n), Real.rpow_two]
      exact div_le_div_of_nonneg_right (hnorm n) (Real.rpow_nonneg (hqpos n).le _)
    have habs : Summable (fun n ↦ ‖a₀ n‖ / q n ^ s.re) :=
      hqsum.of_nonneg_of_le (fun n ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hqpos n).le _))
        hbound
    have hm : HasSum (fun n ↦ Complex.Gamma s * a₀ n / ((c * q n : ℝ) : ℂ) ^ s)
        (mellin f s) := by
      refine hasSum_mellin (p := fun n ↦ c * q n) (a := a₀) (F := f)
        (fun n ↦ Or.inr (mul_pos hc (hqpos n))) (by linarith) ?_ ?_
      · intro t (ht : 0 < t)
        simpa only [T, a₀, f, Complex.ofReal_mul, neg_mul] using
          Complex.hasSum_ofReal.2 (hsum t ht)
      · refine (habs.div_const (c ^ s.re)).congr fun n ↦ ?_
        rw [Real.mul_rpow hc.le (hqpos n).le, div_div, mul_comm (q n ^ s.re)]
    let D := LSeries.term (fun n ↦ (b n : ℂ)) s
    have hD (n : ℕ) : D (n + 1) = a₀ n / (q n : ℂ) ^ s := by
      dsimp only [D, a₀, q]
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
        Complex.ofReal_intCast, Complex.ofReal_natCast]
    have hDs : Summable D := by
      apply (summable_nat_add_iff 1).1
      apply Summable.of_norm
      refine habs.congr fun n ↦ ?_
      rw [hD n, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (hqpos n)]
    have hDsum : HasSum (fun n ↦ D (n + 1)) ((W a).LSeries s) := by
      have hz : D 0 = 0 := by simp [D]
      change HasSum (fun n ↦ D (n + 1)) (∑' n, D n)
      rw [hDs.tsum_eq_zero_add, hz, zero_add]
      exact ((summable_nat_add_iff 1).2 hDs).hasSum
    have hterms (n : ℕ) :
        g s * D (n + 1) = Complex.Gamma s * a₀ n / ((c * q n : ℝ) : ℂ) ^ s := by
      rw [hD n, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le (hqpos n).le]
      exact div_mul_div_comm (Complex.Gamma s) ((c : ℂ) ^ s) (a₀ n) ((q n : ℂ) ^ s)
    have hm' : HasSum (fun n ↦ g s * D (n + 1)) (mellin f s) := by
      simpa only [hterms] using hm
    rw [hLseries s (by linarith), ← hfold]
    exact (hDsum.mul_left (g s)).unique hm'
  have hleft : AnalyticOnNhd ℂ (fun s ↦ g s * L s) {z : ℂ | 0 < z.re} :=
    fun s hs ↦ (hag s hs).mul (hL.analyticAt s)
  have hj : Differentiable ℂ (J 0) := fun s ↦ (hJd 0 s).differentiableAt
  have hrightA : AnalyticOnNhd ℂ (J 0) {z : ℂ | 0 < z.re} :=
    hj.differentiableOn.analyticOnNhd hopen
  have hnear : (fun s ↦ g s * L s) =ᶠ[𝓝 (4 : ℂ)] J 0 := by
    have ho : IsOpen {z : ℂ | 3 < z.re} :=
      Complex.continuous_re.isOpen_preimage (Ioi (3 : ℝ)) isOpen_Ioi
    have h4 : (4 : ℂ) ∈ {z : ℂ | 3 < z.re} := by
      change 3 < (4 : ℂ).re
      norm_num
    exact eventually_of_mem (ho.mem_nhds h4) (fun z hz ↦ hright z hz)
  have heq := hleft.eqOn_of_preconnected_of_eventuallyEq hrightA
    (convex_halfSpace_re_gt 0).isPreconnected
    (show (4 : ℂ) ∈ {z : ℂ | 0 < z.re} by
      change 0 < (4 : ℂ).re
      norm_num) hnear
  have hone : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    change 0 < (1 : ℂ).re
    simp
  have heq₁ : (fun s ↦ g s * L s) =ᶠ[𝓝 (1 : ℂ)] J 0 :=
    eventually_of_mem (hopen.mem_nhds hone) (fun z hz ↦ heq (x := z) hz)
  refine ⟨g, hag 1 hone, by simp [g, Complex.Gamma_one, Complex.cpow_one, hcn], ?_⟩
  intro j
  have hI : H j 1 = (I N j b : ℂ) := by
    simp only [H, mellin, sub_self, Complex.cpow_zero, one_smul, K]
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (show Ioi (1 : ℝ) ⊆ Ioi 0 from Ioi_subset_Ioi (by norm_num))]
    change (∫ t in Ioi (1 : ℝ), (Real.log t : ℂ)^j * (F N b t : ℂ)) = _
    simp_rw [mul_comm ((Real.log _ : ℂ)^j), ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact integral_ofReal
  rw [heq₁.iteratedDeriv_eq j, hJiter]
  change H j 1 + (e : ℂ) * (-1 : ℂ) ^ j * H j (2 - 1) =
    (((1 + (-1 : ℝ)^j * e) * I N j b : ℝ) : ℂ)
  rw [show (2 : ℂ) - 1 = 1 by norm_num, hI]
  push_cast
  ring
