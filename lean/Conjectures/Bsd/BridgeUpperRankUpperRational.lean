import Mathlib
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Bsd.ClosureExportHwCoreMega
import Conjectures.Bsd.ClosureExportRcBalletMega
import Conjectures.Bsd.ClosureExportRcSqVfMega

open Filter Conjectures.Bsd
open scoped Topology

theorem Conjectures.Bsd.BridgeUpperRankUpperRational : (Conjectures.Bsd.BridgeUpperMega.Adapters.StitchToFrozenRankUpperRational) := by
  intro place balletTargets sqTargets core fold runway prism ballet sq pnt
    coupons finish desk activate ec _completion _xi _zeroFree _psi kernel radial
    continued _roots inputs
  have effective := pnt core fold prism
  have tests : ErUpperMegaA.HW.Tests := by
    obtain ⟨cert, mask, money, _, budget, fit, performance, _⟩ := balletTargets
    have dance : ErUpperMegaA.Ballet.Theorem :=
      ballet.ballet_of_run performance
        (ballet.run_machine cert mask money budget fit) runway
    obtain ⟨trop, grid, newton, compression, transfer, book, sweep, relay, dice,
      endgame, vf, forge, board, delta⟩ := sqTargets
    obtain ⟨passage, sound⟩ :=
      sq.sq_soundness trop grid newton compression board delta transfer
    obtain ⟨tight, plus⟩ := sq.sq_tight book sweep relay dice
    have produce : ErUpperMegaA.Targets.VfProducerRun := sq.vf_producer vf forge
    exact @finish place sound tight plus (sq.sq_engine endgame) (@produce place passage)
      (fun {z} F => (@coupons place passage plus z F).1)
      (fun {z} F => (@coupons place passage plus z F).2)
      dance effective desk (@activate) ec
  change ErUpperMegaB.RankUpperRationalProp
  intro E hE L hL
  obtain ⟨hd, heuler⟩ := hL
  let U := {s : ℂ | 1 < s.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have scores (r : ℕ) (hr : (r : Cardinal) ≤ ErUpperMegaB.HW.pointRank E) :
      (∀ s ∈ U, L s ≠ 0) ∧ ErUpperMegaB.HW.Estimate L r := by
    obtain ⟨S, θ, hS, nice, trace, _, cells⟩ := inputs ec tests E hE r hr
    have facts := @ErUpperMegaB.HW.ScalarKernelTheory.kernel_facts kernel S effective hS
    have rs : ErUpperMegaB.Window.RadialScores S θ r :=
      @ErUpperMegaB.Window.RadialOfCellTestsTheory.radial radial S θ
        ErUpperMegaB.Window.clear r cells hS trace facts
    obtain ⟨F, hF, hnz, hest⟩ :=
      @ErUpperMegaB.HW.ContinuedScoresTheory.continued_scores continued E S θ r hS rs nice
    have hdiff : DifferentiableOn ℂ F U :=
      fun _ hs => (hF.diff hs).differentiableWithinAt
    have hnear : L =ᶠ[𝓝 (2 : ℂ)] F := by
      have hbig : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 3 / 2 < s.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (3 : ℝ) / 2 < (2 : ℂ).re by norm_num)
      filter_upwards [hbig] with s hs
      exact (heuler s hs).unique (hF.euler s hs)
    have heq : Set.EqOn L F U :=
      (hd.differentiableOn.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiff.analyticOnNhd hopen) (convex_halfSpace_re_gt 1).isPreconnected
        (show (2 : ℂ) ∈ U by norm_num [U]) hnear
    refine ⟨fun s hs => (heq hs).symm ▸ hnz s hs, ?_⟩
    intro c hc
    filter_upwards [hest c hc, self_mem_nhdsWithin] with x hx hxpos
    have hs : 1 + (x : ℂ) ∈ U := by
      change 0 < x at hxpos
      simp [U, hxpos]
    have hloc : L =ᶠ[𝓝 (1 + (x : ℂ))] F :=
      (eventually_mem_set.mpr (hopen.mem_nhds hs)).mono fun _ hy => heq hy
    rw [(logDeriv_congr_nhds hloc).eq_of_nhds]
    exact hx
  have nonzero := (scores 0 (by simp)).1
  refine ⟨fun s hs => nonzero s (show 1 < s.re by linarith), ?_⟩
  have hfinite : analyticOrderAt L 1 ≠ ⊤ := by
    intro h
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hd.analyticAt).mp h
    exact nonzero 2 (by norm_num [U]) (congrFun hz 2)
  let n := analyticOrderNatAt L 1
  have horder : analyticOrderAt L 1 = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hfinite).symm
  refine ⟨n, horder, ?_⟩
  by_contra h
  have hr : ((n + 1 : ℕ) : Cardinal) ≤ ErUpperMegaB.HW.pointRank E := by
    rw [Nat.cast_add_one, Cardinal.natCast_add_one_le_iff]
    exact lt_of_not_ge h
  have lower := (scores (n + 1) hr).2 ((n : ℝ) + 1 / 2) (by push_cast; linarith)
  obtain ⟨g, hg, hg0, hfactor⟩ := ((hd.analyticAt 1).analyticOrderAt_eq_natCast).mp horder
  have hmul : L =ᶠ[𝓝 (1 : ℂ)] (fun z : ℂ => (z - 1) ^ n) * g := by
    simpa only [smul_eq_mul, Pi.mul_def, EventuallyEq] using hfactor
  have hlocal : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 1 →
      (z - 1) * logDeriv L z = (n : ℂ) + (z - 1) * logDeriv g z := by
    filter_upwards [logDeriv_congr_nhds hmul, hg.eventually_analyticAt,
      hg.continuousAt.eventually_ne hg0] with z hz hgz hne
    intro hz1
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hlin : DifferentiableAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
    have hlog : logDeriv (fun w : ℂ => w - 1) z = 1 / (z - 1) := by
      simp [logDeriv_apply]
    rw [hz, logDeriv_mul (f := fun w : ℂ => (w - 1) ^ n) (g := g) z
      (pow_ne_zero n hsub) hne (hlin.pow n) hgz.differentiableAt,
      logDeriv_fun_pow hlin n, hlog, mul_add]
    congr 1
    field_simp
  have hshift : Tendsto (fun x : ℝ => 1 + (x : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).add ht.ofReal
  have hcont : ContinuousAt (logDeriv g) 1 :=
    hg.deriv.continuousAt.div hg.continuousAt hg0
  have hlim : Tendsto (fun x : ℝ => (n : ℝ) + x * (logDeriv g (1 + (x : ℂ))).re)
      (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hre := (Complex.continuous_re.continuousAt.comp hcont).tendsto.comp hshift
    simpa only [Function.comp_def, zero_mul, add_zero] using
      (tendsto_const_nhds (x := (n : ℝ))).add (ht.mul hre)
  have upper := hlim.eventually (gt_mem_nhds (show (n : ℝ) < n + 1 / 2 by linarith))
  obtain ⟨x, hlo, hup, hlog, hx⟩ :=
    (lower.and (upper.and ((hshift.eventually hlocal).and self_mem_nhdsWithin))).exists
  change 0 < x at hx
  have hx' : 1 + (x : ℂ) ≠ 1 := by simp [hx.ne']
  have heq := congrArg Complex.re (hlog hx')
  simp only [add_sub_cancel_left, Complex.re_ofReal_mul, Complex.add_re, Complex.natCast_re] at heq
  exact (not_lt_of_ge (le_of_eq heq)) (lt_trans hup hlo)
