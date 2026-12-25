import Mathlib
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureExportErUpperMegaA
import Conjectures.Bsd.ClosureExportHwCoreMega

open Conjectures.Bsd.ErUpperMegaB
open Filter
open scoped Topology

theorem Conjectures.Bsd.BridgeUpperErRadialDeficit : (Conjectures.Bsd.BridgeUpperMega.Adapters.StitchToFrozenErRadialDeficit) := by
  intro _ _ _ clean cover prism toPnt scalar cells scores roots existence tests inputs
  have effective := toPnt clean cover prism
  refine @HW.WindowToUpperRootsTheory.deficit_of_radial roots ?_
  intro E hE
  have obtainL (r : ℕ) (hr : (r : Cardinal) ≤ HW.pointRank E) :
      ∃ L : ℂ → ℂ, HW.Continued E L ∧ (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
        HW.Estimate L r := by
    obtain ⟨S, θ, hS, nice, trace, _, cell⟩ := inputs existence tests E hE r hr
    have kernel := @HW.ScalarKernelTheory.kernel_facts scalar S effective hS
    have radial := @Window.RadialOfCellTestsTheory.radial cells S θ Window.clear r
      cell hS trace kernel
    have hclear : Window.colored θ Window.clear = θ := by
      funext p
      simp [Window.colored, Window.clear]
    rw [hclear] at radial
    exact @HW.ContinuedScoresTheory.continued_scores scores E S θ r hS radial nice
  obtain ⟨L, hL, hnz, _⟩ := obtainL 0 (by simp)
  refine ⟨L, hL.euler, fun s hs => ⟨hL.diff hs, hnz s hs⟩, ?_⟩
  intro r hr c hc
  obtain ⟨M, hM, _, estimate⟩ := obtainL r hr
  let U := {s : ℂ | 1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have analytic (F : ℂ → ℂ) (hF : HW.Continued E F) : AnalyticOnNhd ℂ F U :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hF.diff (s := s) hs).differentiableWithinAt) hU
  have near : L =ᶠ[𝓝 (2 : ℂ)] M := by
    have ho : IsOpen {s : ℂ | 3 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have htwo : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
      change (3 : ℝ) / 2 < (2 : ℂ).re
      norm_num
    exact (ho.eventually_mem htwo).mono fun s hs =>
      (hL.euler s hs).unique (hM.euler s hs)
  have htwo : (2 : ℂ) ∈ U := by
    change (1 : ℝ) < (2 : ℂ).re
    norm_num
  have agree : Set.EqOn L M U :=
    (analytic L hL).eqOn_of_preconnected_of_eventuallyEq (analytic M hM)
      (convex_halfSpace_re_gt 1).isPreconnected htwo near
  filter_upwards [estimate c hc, self_mem_nhdsWithin] with x hx xpos
  have hs : 1 + (x : ℂ) ∈ U := by
    change 1 < (1 + (x : ℂ)).re
    simpa using (show 0 < x from xpos)
  have heq : L =ᶠ[𝓝 (1 + (x : ℂ))] M :=
    (hU.eventually_mem hs).mono fun _ hz => agree hz
  rw [heq.deriv_eq, agree hs]
  exact hx
