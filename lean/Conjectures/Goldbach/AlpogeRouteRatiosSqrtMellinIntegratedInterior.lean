import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEffectiveInterior
import Conjectures.Goldbach.AlpogeRouteRatiosExplicitAffineTransfer
import Conjectures.Goldbach.AlpogeRouteRatiosMellinBoxAntidiagonalIntegral
import Conjectures.Goldbach.AlpogeRouteRatiosSharpMixedCauchy
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinExplicitParity
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Parity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric Complex GouParityRecovery

open scoped Topology Classical
open Complex Set MeasureTheory GouParityRecovery AffineTransferMain

namespace SqrtInteriorModel
noncomputable section

/- The parity-model identities are adapted from GouRatiosPointwiseContinuation.MainParity
   and AlpogeRouteRatiosSqrtMellinWideBox (Apache-2.0), replacing the unsigned
   main term by the definition from AlpogeRouteRatiosExplicitAffineTransfer. -/

def error (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  GouParityRecovery.ratio q a b s t - AffineTransferMain.rawRegularized q a b s t

theorem error_eq (q : ℕ) [NeZero q] (a b s t : ℂ) :
    error q a b s t = AffineTransferCore.err q a b s t := rfl

theorem X_gamma (q e:ℕ) (_hq:0<q) (a:ℂ) (ha:0<a.re) :
    X q e a=(q:ℂ)^(1/2-a)*gamma e (1-a)/gamma e a := by
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Complex.Gamma ((a+(e:ℂ))/2)≠0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.div_ofNat_re,Complex.add_re,Complex.natCast_re]
    have he : (0:ℝ)≤e := Nat.cast_nonneg e
    linarith)
  have hp1 : (Real.pi:ℂ)^(1/2-a)≠0 := Complex.cpow_ne_zero_iff.mpr (.inl hπ)
  have hp2 : (Real.pi:ℂ)^(-(a+(e:ℂ))/2)≠0 := Complex.cpow_ne_zero_iff.mpr (.inl hπ)
  unfold X gamma
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def]
  rw [← Complex.ofReal_natCast,Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg q) Real.pi_pos.le]
  have hp : (Real.pi:ℂ)^(1/2-a)*(Real.pi:ℂ)^(-(1-a+(e:ℂ))/2)=
      (Real.pi:ℂ)^(-(a+(e:ℂ))/2) := by
    rw [← Complex.cpow_add _ _ hπ]
    congr 1
    ring
  field_simp
  ring_nf at hp ⊢
  rw [← hp]

theorem h_X_pair (q e:ℕ) [NeZero q] (a b:ℂ) (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1) :
    h q e a b*(X q e a*X q e b)=1 := by
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hgam (z:ℂ) (hz:0<z.re) : gamma e z≠0 := Complex.Gammaℝ_ne_zero_of_re_pos (by
    rw [Complex.add_re,Complex.natCast_re]
    have he:(0:ℝ)≤e:=Nat.cast_nonneg e
    linarith)
  have hga:=hgam a ha
  have hgb:=hgam b hb
  have hgar:=hgam (1-a) (by simp only [Complex.sub_re,Complex.one_re]; linarith)
  have hgbr:=hgam (1-b) (by simp only [Complex.sub_re,Complex.one_re]; linarith)
  rw [X_gamma q e hq a ha,X_gamma q e hq b hb]
  unfold h
  have hp : (q:ℂ)^(a+b-1)*(q:ℂ)^(1/2-a)*(q:ℂ)^(1/2-b)=1 := by
    rw [← Complex.cpow_add _ _ hq0,← Complex.cpow_add _ _ hq0]
    have he : (a+b-1+(1/2-a))+(1/2-b)=0 := by ring
    rw [he,Complex.cpow_zero]
  field_simp
  convert hp using 1; ring_nf


theorem h_eq_reflected_X (q e:ℕ) [NeZero q] (a b:ℂ) (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1) :
    h q e a b=X q e (1-b)*X q e (1-a) := by
  have hx:=h_X_pair q e a b ha ha1 hb hb1
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hxa:=X_reflect q e hq a ha ha1
  have hxb:=X_reflect q e hq b hb hb1
  have hn : X q e a*X q e b≠0 := by intro he; rw [he,mul_zero] at hx; exact zero_ne_one hx
  apply mul_right_cancel₀ hn
  rw [hx]
  calc
    (1:ℂ) = (X q e a*X q e (1-a))*(X q e b*X q e (1-b)) := by rw [hxa,hxb]; ring
    _ = _ := by ring

theorem parity_model_algebra (h0 h1 m0 m1 x0 x1 U V:ℂ)
    (hx0:h0*x0=1) (hx1:h1*x1=1) (hd:h0-h1≠0) :
    (2*((m0+m1)*V+(m0*h0+m1*h1)*U)-(h0+h1)*((m0+m1)*U+(m0*x0+m1*x1)*V))/(h0-h1)=
      (m0-m1)*U+(m0*x0-m1*x1)*V := by
  apply (div_eq_iff hd).mpr
  linear_combination -2*m0*V*hx0-2*m1*V*hx1

def signedH (q:ℕ) [NeZero q] (a b:ℂ) : ℂ :=
  (Me q 0:ℂ)*X q 0 a*X q 0 b-(Me q 1:ℂ)*X q 1 a*X q 1 b

def parityMain (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  ((Me q 0:ℂ)-(Me q 1:ℂ))*Z q (a+b)*B q a b s t+
    signedH q a b*Z q (2-a-b)*B q (1-b) (1-a) s t

theorem reflected_H (q:ℕ) [NeZero q] (a b:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1) :
    H q (1-b) (1-a)=(Me q 0:ℂ)*h q 0 a b+(Me q 1:ℂ)*h q 1 a b := by
  rw [h_eq_reflected_X q 0 a b ha ha1 hb hb1,h_eq_reflected_X q 1 a b ha ha1 hb hb1]
  unfold H
  ring

theorem recovered_main (q:ℕ) [NeZero q] (a b s t:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1)
    (hlo:1<a.re+b.re) (hhi:a.re+b.re<2) :
    (2*rawRegularized q (1-b) (1-a) s t-(h q 0 a b+h q 1 a b)*rawRegularized q a b s t)/
      (h q 0 a b-h q 1 a b)=parityMain q a b s t := by
  have hh:=parity_model_algebra (h q 0 a b) (h q 1 a b) (Me q 0:ℂ) (Me q 1:ℂ)
    (X q 0 a*X q 0 b) (X q 1 a*X q 1 b)
    (Z q (a+b)*B q a b s t) (Z q (2-a-b)*B q (1-b) (1-a) s t)
    (h_X_pair q 0 a b ha ha1 hb hb1) (h_X_pair q 1 a b ha ha1 hb hb1)
    (parity_denominator_ne ha hb hlo hhi)
  unfold rawRegularized parityMain signedH
  rw [reflected_H q a b ha ha1 hb hb1]
  have hp : ((P q).card:ℂ)=(Me q 0:ℂ)+(Me q 1:ℂ) := by
    have hh := parity_count q (P q)
    have hm : Me q 0+Me q 1=(P q).card := by simpa only [Me,pow_zero,pow_one] using hh
    exact_mod_cast hm.symm
  rw [hp]
  rw [show (1-b)+(1-a)=2-a-b by ring,show 2-(1-b)-(1-a)=a+b by ring,
    show 1-(1-a)=a by ring,show 1-(1-b)=b by ring]
  unfold H
  convert hh using 1 <;> ring

def sw (s t : ℂ) : ℂ :=
  Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/Complex.Gamma (s+t+1)*
    mellin (fun x : ℝ => ((Real.exp (20*(1-x))*(if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1)))^2 : ℝ):ℂ)) (s+t+1)

def shiftedError (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  2*(sw s t/(h q 0 a b-h q 1 a b))*error q (1-b) (1-a) s t-
    (sw s t*(h q 0 a b+h q 1 a b)/(h q 0 a b-h q 1 a b))*error q a b s t

theorem shifted_error_eq (q:ℕ) [NeZero q] (hq:1<q) (a b s t:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1)
    (hlo:1<a.re+b.re) (hhi:a.re+b.re<2) :
    shiftedError q a b s t=
      sw s t*(parityRatio q a b s t-parityMain q a b s t) := by
  have hg : ∀ χ∈GouParityRecovery.prim q, χ.gammaFactor a≠0 ∧ χ.gammaFactor b≠0 := by
    intro χ hχ
    have hga (z:ℂ) (hz:0<z.re) : χ.gammaFactor z≠0 := by
      rw [gamma_parity χ z]
      unfold gamma
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re,Complex.natCast_re]
      have he : (0:ℝ)≤(if χ.Even then (0:ℕ) else 1) := Nat.cast_nonneg _
      linarith
    exact ⟨hga a ha,hga b hb⟩
  rw [parity_recovery (by omega) a b s t hg (parity_denominator_ne ha hb hlo hhi),
    ← recovered_main q a b s t ha ha1 hb hb1 hlo hhi]
  unfold shiftedError error
  ring

end
end SqrtInteriorModel

open Complex Set Metric
open scoped Classical

namespace SqrtInteriorCauchy

noncomputable section

open AffineTransferMain GouParityRecovery SqrtInteriorModel

def signed (w : ℂ) (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  w * (parityRatio q a b s t - parityMain q a b s t)

private theorem parityRatio_curve_diff (q : ℕ) [NeZero q] {U : Set ℂ} {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (ha₁ : ∀ z ∈ U, (a z).re < 1) (hb₁ : ∀ z ∈ U, (b z).re < 1)
    (s t : ℂ) :
    DifferentiableOn ℂ (fun z => parityRatio q (a z) (b z) s t) U := by
  intro z hz
  unfold parityRatio
  apply DifferentiableWithinAt.fun_sum
  intro χ _
  have han : a z ≠ 1 := by
    intro he
    have h := ha₁ z hz
    simpa only [he, Complex.one_re, lt_self_iff_false] using h
  have hbn : b z ≠ 1 := by
    intro he
    have h := hb₁ z hz
    simpa only [he, Complex.one_re, lt_self_iff_false] using h
  have hla := (χ.differentiableAt_LFunction (a z) (Or.inl han)).comp_differentiableWithinAt z (ha z hz)
  have hlb := ((χ⁻¹).differentiableAt_LFunction (b z) (Or.inl hbn)).comp_differentiableWithinAt z (hb z hz)
  exact ((hla.mul hlb).div_const _).const_mul _

theorem signed_curve_diff (w : ℂ) (hGRH : AffineTransferHypothesis.GRH)
    (q : ℕ) [NeZero q] (hq : 1 < q) {U : Set ℂ} (hU : IsOpen U)
    {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (haR : ∀ z ∈ U, 1/4 < (a z).re ∧ (a z).re < 3/4)
    (hbR : ∀ z ∈ U, 1/4 < (b z).re ∧ (b z).re < 3/4)
    (hab : ∀ z ∈ U, 1 < (a z).re + (b z).re)
    (s t : ℂ) (hs : 1/2 < s.re) (ht : 1/2 < t.re) :
    DifferentiableOn ℂ (fun z => signed w q (a z) (b z) s t) U := by
  have hpa : ∀ z ∈ U, (a z).re < 1 := by
    intro z hz
    linarith [(haR z hz).2]
  have hpb : ∀ z ∈ U, (b z).re < 1 := by
    intro z hz
    linarith [(hbR z hz).2]
  have hR := parityRatio_curve_diff q ha hb hpa hpb s t
  have hZ {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hn : ∀ z ∈ U, f z ≠ 1) :
      DifferentiableOn ℂ (fun z => Z q (f z)) U := by
    intro z hz
    exact ((differentiableAt_riemannZeta (hn z hz)).mul
      (AffineTransferReciprocal.finiteEuler_diff q _)).comp_differentiableWithinAt z (hf z hz)
  have hZdir : DifferentiableOn ℂ (fun z => Z q (a z + b z)) U := by
    apply hZ (ha.add hb)
    intro z hz h
    have he := congrArg Complex.re h
    simp only [Pi.add_apply, Complex.add_re, Complex.one_re] at he
    linarith [hab z hz]
  have hZref : DifferentiableOn ℂ (fun z => Z q (2 - a z - b z)) U := by
    have hf : DifferentiableOn ℂ (fun z => 2 - a z - b z) U :=
      ((differentiableOn_const 2).sub ha).sub hb
    apply hZ hf
    intro z hz h
    have he := congrArg Complex.re h
    norm_num [Complex.sub_re] at he
    linarith [hab z hz]
  have hst : 3/4 ≤ (s+t).re := by rw [Complex.add_re]; linarith
  have hBdir := B_curve_diff hGRH q hU ha hb (c := s) (d := t)
    (by intro z hz; rw [Complex.add_re]; linarith [(haR z hz).1])
    (by intro z hz; rw [Complex.add_re]; linarith [(hbR z hz).1]) hst
  have hB_ref : DifferentiableOn ℂ (fun z => B q (1-b z) (1-a z) s t) U := by
    apply B_curve_diff hGRH q hU ((differentiableOn_const 1).sub hb) ((differentiableOn_const 1).sub ha)
    · intro z hz
      simp only [Pi.sub_apply, Complex.add_re, Complex.sub_re, Complex.one_re]
      linarith [(hbR z hz).2]
    · intro z hz
      simp only [Pi.sub_apply, Complex.add_re, Complex.sub_re, Complex.one_re]
      linarith [(haR z hz).2]
    · exact hst
  have hXa (e : ℕ) : DifferentiableOn ℂ (fun z => X q e (a z)) U := by
    intro z hz
    exact (X_diff q e (by omega) _ (by linarith [(haR z hz).1]) (hpa z hz)).comp_differentiableWithinAt z (ha z hz)
  have hXb (e : ℕ) : DifferentiableOn ℂ (fun z => X q e (b z)) U := by
    intro z hz
    exact (X_diff q e (by omega) _ (by linarith [(hbR z hz).1]) (hpb z hz)).comp_differentiableWithinAt z (hb z hz)
  have hH : DifferentiableOn ℂ (fun z => signedH q (a z) (b z)) U :=
    (((hXa 0).const_mul _).mul (hXb 0)).sub (((hXa 1).const_mul _).mul (hXb 1))
  have hMain : DifferentiableOn ℂ (fun z => parityMain q (a z) (b z) s t) U :=
    ((hZdir.const_mul _).mul hBdir).add ((hH.mul hZref).mul hB_ref)
  exact (hR.sub hMain).const_mul w

private theorem shift_geometry {η ρ : ℝ} (hη : 0 < η) (hηmax : η ≤ 1/16)
    (hρmax : ρ ≤ η/4) {s u : ℂ} (hs : s.re = 1/2+η) (hu : ‖u‖ ≤ ρ) :
    (1/4 < (s+u).re ∧ (s+u).re < 3/4) ∧ 1/2+3*η/4 ≤ (s+u).re := by
  have h := abs_le.mp ((Complex.abs_re_le_norm u).trans (hu.trans hρmax))
  rw [Complex.add_re, hs]
  exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1]⟩

theorem separately_left (w : ℂ) (hGRH : AffineTransferHypothesis.GRH)
    (q : ℕ) [NeZero q] (hq : 1<q) {η ρ : ℝ}
    (hη : 0<η) (hηmax : η≤1/16) (hρmax : ρ≤η/4)
    {s t v : ℂ} (hs : s.re = 1/2+η) (ht : t.re = 1/2+η) (hv : ‖v‖<ρ) :
    DifferentiableOn ℂ (fun u : ℂ => signed w q (s+u) (t+v) s t) (ball 0 ρ) := by
  have htgeom := shift_geometry hη hηmax hρmax ht hv.le
  have hsgeom (u : ℂ) (hu : u ∈ ball 0 ρ) :=
    shift_geometry hη hηmax hρmax hs (mem_ball_zero_iff.mp hu).le
  apply signed_curve_diff w hGRH q hq isOpen_ball
    ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
  · exact fun u hu => (hsgeom u hu).1
  · exact fun _ _ => htgeom.1
  · intro u hu
    change 1 < (s+u).re + (t+v).re
    linarith [(hsgeom u hu).2, htgeom.2]
  · rw [hs]; linarith
  · rw [ht]; linarith

theorem separately_right (w : ℂ) (hGRH : AffineTransferHypothesis.GRH)
    (q : ℕ) [NeZero q] (hq : 1<q) {η ρ : ℝ}
    (hη : 0<η) (hηmax : η≤1/16) (hρmax : ρ≤η/4)
    {s t u : ℂ} (hs : s.re = 1/2+η) (ht : t.re = 1/2+η) (hu : ‖u‖<ρ) :
    DifferentiableOn ℂ (fun v : ℂ => signed w q (s+u) (t+v) s t) (ball 0 ρ) := by
  have hsgeom := shift_geometry hη hηmax hρmax hs hu.le
  have htgeom (v : ℂ) (hv : v ∈ ball 0 ρ) :=
    shift_geometry hη hηmax hρmax ht (mem_ball_zero_iff.mp hv).le
  apply signed_curve_diff w hGRH q hq isOpen_ball
    (differentiableOn_const (s+u)) ((differentiableOn_const t).add differentiableOn_id)
  · exact fun _ _ => hsgeom.1
  · exact fun v hv => (htgeom v hv).1
  · intro v hv
    change 1 < (s+u).re + (t+v).re
    linarith [hsgeom.2, (htgeom v hv).2]
  · rw [hs]; linarith
  · rw [ht]; linarith


end
end SqrtInteriorCauchy

namespace SqrtInteriorAffine

theorem log_lower (q : ℕ) (hq : 3 ≤ q) :
    1 ≤ Real.log (2*(q:ℝ)) := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  exact (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_three.le.trans (by linarith))

theorem radius_bounds {η ρ : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ η/4) :
    0 < η+ρ ∧ η+ρ ≤ 1/8 := by
  constructor <;> linarith


theorem shift_geometry {η : ℝ} {z u : ℂ} (hη : 0 < η) (hηmax : η ≤ 1 / 16)
    (hz : z.re = 1 / 2 + η) (hu : ‖u‖ ≤ η / 4) :
    (1 / 4 < (z+u).re ∧ (z+u).re < 3 / 4) ∧
      (1 / 2 < (z+u).re ∧ (z+u).re < 1) := by
  have h := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  rw [Complex.add_re, hz]
  exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, ⟨by linarith [h.1], by linarith [h.2]⟩⟩


end SqrtInteriorAffine

namespace SqrtIntegratedShape

noncomputable def f (q : ℕ) [NeZero q] (s t u v : ℂ) : ℂ :=
  SqrtInteriorCauchy.signed (SqrtInteriorModel.sw s t) q (s+u) (t+v) s t

set_option maxHeartbeats 1800000 in
theorem bounded (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    {η ρ U L : ℝ} (hη : 0 < η) (hηmax : η ≤ 1/16) (hρ : 0 < ρ)
    (hρmax : ρ ≤ η/4) (hL : 1 ≤ L) (hU : 0 ≤ U)
    {s t : ℂ} (hs : s.re = 1/2+η) (ht : t.re = 1/2+η)
    (hsi : |s.im| ≤ 90*L) (hti : |t.im| ≤ 90*L)
    (hcoarse : ∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
      |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 →
      ‖SqrtInteriorModel.error q a b s t‖ ≤ U) :
    ∃ M : ℝ, ∀ u v : ℂ, ‖u‖ < ρ → ‖v‖ < ρ → ‖f q s t u v‖ ≤ M := by
  let J := (1+|s.im|)^2 * (1+|t.im|)^2 * Real.exp (-(5/4)*|(s+t).im|)
  let A := (32*Real.exp 21/η) * (q:ℝ)^(-(3/2)*η) * J
  let B := (Real.exp 21/(8*η))*J
  refine ⟨2*A*U+B*U, ?_⟩
  intro u v hu hv
  have hshift (z w : ℂ) (hz : z.re = 1/2+η) (hw : ‖w‖ ≤ ρ) (hzi : |z.im| ≤ 90*L) :
      |(z+w).re-1/2| ≤ 1/8 ∧ |(z+w).im| ≤ 100*L := by
    have hre := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    have him := (Complex.abs_im_le_norm w).trans hw
    constructor
    · rw [Complex.add_re, hz]
      exact abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
    · rw [Complex.add_im]
      exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨ha, hai⟩ := hshift s u hs hu.le hsi
  obtain ⟨hb, hbi⟩ := hshift t v ht hv.le hti
  have hlo := (SqrtInteriorAffine.shift_geometry hη hηmax hs (hu.le.trans hρmax)).2.1
  have hhi := (SqrtInteriorAffine.shift_geometry hη hηmax ht (hv.le.trans hρmax)).2.1
  have hne : s+u+(t+v) ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re] at hr hlo hhi
    linarith
  have hrne : (1-(t+v))+(1-(s+u)) ≠ 1 := by
    intro he
    apply hne
    linear_combination -he
  have refl (z : ℂ) : |(1-z).re-1/2| = |z.re-1/2| := by
    rw [Complex.sub_re, Complex.one_re, show 1-z.re-1/2 = -(z.re-1/2) by ring, abs_neg]
  have reflIm (z : ℂ) : |(1-z).im| = |z.im| := by simp
  have hD := hcoarse (s+u) (t+v) ha hb hai hbi hne
  have hR := hcoarse (1-(t+v)) (1-(s+u)) (by simpa only [refl] using hb)
    (by simpa only [refl] using ha) (by simpa only [reflIm] using hbi)
    (by simpa only [reflIm] using hai) hrne
  have hc := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinExplicitParity
    η ρ hη hηmax hρ.le hρmax q hq s t u v hs ht hu.le hv.le
  have hca : ‖SqrtInteriorModel.sw s t / (h q 0 (s+u) (t+v)-h q 1 (s+u) (t+v))‖ ≤ A := by
    rw [show A = (32*Real.exp 21/η) * (q:ℝ)^(-(3/2)*η) *
      (1+|s.im|)^2 * (1+|t.im|)^2 * Real.exp (-(5/4)*|(s+t).im|) by dsimp only [A,J]; ring]
    exact hc.2.1
  have hcb : ‖SqrtInteriorModel.sw s t * (h q 0 (s+u) (t+v)+h q 1 (s+u) (t+v)) /
      (h q 0 (s+u) (t+v)-h q 1 (s+u) (t+v))‖ ≤ B := by
    rw [show B = (Real.exp 21/(8*η))*(1+|s.im|)^2 *
      (1+|t.im|)^2 * Real.exp (-(5/4)*|(s+t).im|) by dsimp only [B,J]; ring]
    exact hc.2.2
  have hga := SqrtInteriorAffine.shift_geometry hη hηmax hs (hu.le.trans hρmax)
  have hgb := SqrtInteriorAffine.shift_geometry hη hηmax ht (hv.le.trans hρmax)
  have he := SqrtInteriorModel.shifted_error_eq q (by omega) (s+u) (t+v) s t
    (by linarith [hga.1.1]) (by linarith [hga.1.2])
    (by linarith [hgb.1.1]) (by linarith [hgb.1.2])
    (by linarith [hga.2.1, hgb.2.1]) (by linarith [hga.2.2, hgb.2.2])
  change ‖SqrtInteriorCauchy.signed (SqrtInteriorModel.sw s t) q (s+u) (t+v) s t‖ ≤ _
  rw [show SqrtInteriorCauchy.signed (SqrtInteriorModel.sw s t) q (s+u) (t+v) s t =
      SqrtInteriorModel.shiftedError q (s+u) (t+v) s t from he.symm]
  unfold SqrtInteriorModel.shiftedError
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
  change 2*‖SqrtInteriorModel.sw s t / _‖*‖SqrtInteriorModel.error q _ _ s t‖ +
    ‖SqrtInteriorModel.sw s t * _ / _‖*‖SqrtInteriorModel.error q _ _ s t‖ ≤ _
  gcongr

end SqrtIntegratedShape

open MeasureTheory Set
open scoped BigOperators

namespace SqrtIntegratedKernelMeasurable

noncomputable section

def point (η y : ℝ) : ℂ := ((1/2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I

def sinc (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x-1)) / (Real.pi * (x-1))

def w (x : ℝ) : ℂ := ((Real.exp (20*(1-x)) * (sinc x)^2 : ℝ) : ℂ)

def W (s t : ℂ) : ℂ :=
  Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
    Complex.Gamma (s+t+1) * mellin w (s+t+1)

def zetaQ (q : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ)^(-s))

def euler (q : ℕ) (a b c d : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
    ((1 - (p : ℂ)^(-c-d)) * (1 - (p : ℂ)^(-a-d) - (p : ℂ)^(-b-c) + (p : ℂ)^(-c-d))) /
      ((1 - (p : ℂ)^(-a-d)) * (1 - (p : ℂ)^(-b-c))) else 1

def invq (q : ℕ) (z : ℂ) : ℂ := if z = 1 then 0 else (zetaQ q z)⁻¹

def Bq (q : ℕ) (a b s t : ℂ) : ℂ :=
  zetaQ q (s+t) * invq q (a+t) * invq q (b+s) * euler q a b s t

def prim (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

def Me (q : ℕ) [NeZero q] (e : ℕ) : ℕ := by
  classical
  exact ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ)^e)).card

def X (q e : ℕ) (s : ℂ) : ℂ :=
  ((q : ℂ)/(Real.pi : ℂ))^(1/2-s) * Complex.Gamma ((1-s+(e:ℂ))/2) /
    Complex.Gamma ((s+(e:ℂ))/2)

def signedH (q : ℕ) [NeZero q] (a b : ℂ) : ℂ :=
  (Me q 0 : ℂ)*X q 0 a*X q 0 b-(Me q 1 : ℂ)*X q 1 a*X q 1 b

def signedR (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ∑ χ ∈ prim q, χ (-1 : ZMod q) *
    (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))

def F (q : ℕ) [NeZero q] (s t u v : ℂ) : ℂ :=
  let a := s+u
  let b := t+v
  W s t * (signedR q a b s t -
    ((Me q 0 : ℂ)-(Me q 1 : ℂ))*zetaQ q (a+b)*Bq q a b s t -
    signedH q a b*zetaQ q (2-a-b)*Bq q (1-b) (1-a) s t)

theorem sinc_eq (x : ℝ) : sinc x = Real.sinc (Real.pi * (x-1)) := by
  by_cases hx : x = 1
  · simp [sinc, hx]
  · rw [sinc, ite_eq_right hx,
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]

private theorem measurable_gamma : Measurable Complex.Gamma := by
  let P : Set ℂ := Set.range (fun n : ℕ => -(n : ℂ))
  have h : ContinuousOn Complex.Gamma Pᶜ := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z (fun n hn => ?_)).continuousAt.continuousWithinAt
    exact hz ⟨n, hn.symm⟩
  exact h.measurable_of_countable_compl (by simpa only [compl_compl, P] using Set.countable_range _)

private theorem measurable_mellin : Measurable (fun z : ℂ => mellin w z) := by
  have hw : Continuous w := by
    unfold w
    simp_rw [sinc_eq]
    fun_prop
  have h : Measurable (fun p : ℂ × ℝ => (p.2 : ℂ) ^ (p.1-1) * w p.2) :=
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow
      (measurable_fst.sub measurable_const)).mul (hw.measurable.comp measurable_snd)
  have hm := (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  simpa only [mellin, smul_eq_mul] using hm

theorem measurable_W {α : Type*} [MeasurableSpace α] {s t : α → ℂ}
    (hs : Measurable s) (ht : Measurable t) : Measurable (fun p => W (s p) (t p)) := by
  have hst := (hs.add ht).add_const (1 : ℂ)
  unfold W
  exact (((measurable_gamma.comp (hs.add_const (1/2))).mul
    (measurable_gamma.comp (ht.add_const (1/2)))).div (measurable_gamma.comp hst)).mul
    (measurable_mellin.comp hst)

private theorem measurable_zeta : Measurable riemannZeta := by
  have h : ContinuousOn riemannZeta ({(1 : ℂ)}ᶜ) := by
    intro z hz
    exact (differentiableAt_riemannZeta (by simpa using hz)).continuousAt.continuousWithinAt
  exact h.measurable_of_countable_compl (by simp)

theorem measurable_zetaQ (q : ℕ) : Measurable (zetaQ q) := by
  unfold zetaQ
  apply measurable_zeta.mul
  apply Finset.measurable_fun_prod
  intro p _
  exact measurable_const.sub ((measurable_const (a := (p:ℂ))).pow measurable_id.neg)

theorem measurable_euler {α : Type*} [MeasurableSpace α] (q : ℕ) {a b c d : α → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d) :
    Measurable (fun p => euler q (a p) (b p) (c p) (d p)) := by
  classical
  unfold euler
  apply Measurable.tprod
  intro p
  by_cases hp : Nat.Prime p ∧ ¬p ∣ q
  · simp only [ite_eq_left hp]
    have hcd := (measurable_const (a := (p:ℂ))).pow (hc.neg.sub hd)
    have had := (measurable_const (a := (p:ℂ))).pow (ha.neg.sub hd)
    have hbc := (measurable_const (a := (p:ℂ))).pow (hb.neg.sub hc)
    exact ((measurable_const.sub hcd).mul
      (((measurable_const.sub had).sub hbc).add hcd)).div
      ((measurable_const.sub had).mul (measurable_const.sub hbc))
  · simp only [ite_eq_right hp]
    exact measurable_const

private theorem measurable_invq (q : ℕ) : Measurable (invq q) := by
  unfold invq
  exact Measurable.ite (measurableSet_singleton _) measurable_const (measurable_zetaQ q).inv

theorem measurable_Bq {α : Type*} [MeasurableSpace α] (q : ℕ) {a b s t : α → ℂ}
    (ha : Measurable a) (hb : Measurable b) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun p => Bq q (a p) (b p) (s p) (t p)) := by
  unfold Bq
  exact ((((measurable_zetaQ q).comp (hs.add ht)).mul
    ((measurable_invq q).comp (ha.add ht))).mul
    ((measurable_invq q).comp (hb.add hs))).mul (measurable_euler q ha hb hs ht)

private theorem measurable_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Measurable χ.LFunction := by
  have h : ContinuousOn χ.LFunction ({(1 : ℂ)}ᶜ) := by
    intro z hz
    exact (χ.differentiableAt_LFunction z (Or.inl (by simpa using hz))).continuousAt.continuousWithinAt
  exact h.measurable_of_countable_compl (by simp)

private theorem measurable_signedR {α : Type*} [MeasurableSpace α] (q : ℕ) [NeZero q]
    {a b s t : α → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun p => signedR q (a p) (b p) (s p) (t p)) := by
  unfold signedR
  apply Finset.measurable_fun_sum
  intro χ _
  have hχ := measurable_LFunction χ
  have hχ' := measurable_LFunction (star χ)
  exact measurable_const.mul (((hχ.comp ha).mul (hχ'.comp hb)).div
    ((hχ.comp hs).mul (hχ'.comp ht)))

private theorem measurable_X (q e : ℕ) : Measurable (X q e) := by
  unfold X
  exact ((measurable_const.pow (measurable_const.sub measurable_id)).mul
    (measurable_gamma.comp ((measurable_const.sub measurable_id).add_const _ |>.div_const _))).div
    (measurable_gamma.comp ((measurable_id.add_const _).div_const _))

private theorem measurable_signedH {α : Type*} [MeasurableSpace α] (q : ℕ) [NeZero q]
    {a b : α → ℂ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun p => signedH q (a p) (b p)) := by
  unfold signedH
  exact (((measurable_const.mul ((measurable_X q 0).comp ha)).mul ((measurable_X q 0).comp hb))).sub
    ((measurable_const.mul ((measurable_X q 1).comp ha)).mul ((measurable_X q 1).comp hb))

theorem measurable_F {α : Type*} [MeasurableSpace α] (q : ℕ) [NeZero q]
    {s t u v : α → ℂ} (hs : Measurable s) (ht : Measurable t)
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun p => F q (s p) (t p) (u p) (v p)) := by
  have ha := hs.add hu
  have hb := ht.add hv
  have hB := measurable_Bq q ha hb hs ht
  have hBr := measurable_Bq q
    ((measurable_const (a := (1 : ℂ))).sub hb)
    ((measurable_const (a := (1 : ℂ))).sub ha) hs ht
  have hz := (measurable_zetaQ q).comp (ha.add hb)
  have hzr := (measurable_zetaQ q).comp (((measurable_const (a := (2 : ℂ))).sub ha).sub hb)
  unfold F
  dsimp only
  exact (measurable_W hs ht).mul
    (((measurable_signedR q ha hb hs ht).sub ((measurable_const.mul hz).mul hB)).sub
      (((measurable_signedH q ha hb).mul hzr).mul hBr))

theorem measurable_fixed (q : ℕ) [NeZero q] (η : ℝ) (u v : ℂ) :
    Measurable (fun p : ℝ × ℝ => F q (point η p.1) (point η p.2) u v) := by
  have hp : Continuous (point η) := by unfold point; fun_prop
  exact measurable_F q (hp.measurable.comp measurable_fst)
    (hp.measurable.comp measurable_snd) measurable_const measurable_const

theorem measurable_uncurried (q : ℕ) [NeZero q] (η : ℝ) :
    Measurable (fun p : (ℝ × ℝ) × ℂ × ℂ =>
      F q (point η p.1.1) (point η p.1.2) p.2.1 p.2.2) := by
  have hp : Continuous (point η) := by unfold point; fun_prop
  exact measurable_F q (hp.measurable.comp measurable_fst.fst)
    (hp.measurable.comp measurable_fst.snd) measurable_snd.fst measurable_snd.snd

end

end SqrtIntegratedKernelMeasurable

namespace SqrtIntegratedBridge

open SqrtIntegratedKernelMeasurable

private theorem zeta_eq (q : ℕ) (z : ℂ) : zetaQ q z = AffineTransferMain.Z q z := rfl

private theorem me_eq (q : ℕ) [NeZero q] (e : ℕ) :
    SqrtIntegratedKernelMeasurable.Me q e = AffineTransferMain.Me q e := rfl

private theorem x_eq (q e : ℕ) (z : ℂ) :
    SqrtIntegratedKernelMeasurable.X q e z = AffineTransferMain.X q e z := rfl

private theorem prim_eq (q : ℕ) [NeZero q] :
    SqrtIntegratedKernelMeasurable.prim q = GouParityRecovery.prim q := rfl

private theorem p_eq (q : ℕ) [NeZero q] :
    SqrtIntegratedKernelMeasurable.prim q = AffineTransferMain.P q := rfl

theorem B_eq (q : ℕ) (a b s t : ℂ) :
    Bq q a b s t = AffineTransferMain.B q a b s t := by
  unfold Bq AffineTransferMain.B
  have hinv (z : ℂ) : invq q z = AffineTransferReciprocal.invZetaQ q z :=
    AffineTransferCore.inv_identity q z
  rw [hinv, hinv]
  rfl

theorem signed_eq (q : ℕ) [NeZero q] (s t u v : ℂ) :
    F q s t u v = SqrtIntegratedShape.f q s t u v := by
  have hr (a b : ℂ) : signedR q a b s t = GouParityRecovery.parityRatio q a b s t := by
    simp only [signedR, GouParityRecovery.parityRatio, MulChar.star_eq_inv, prim_eq]
  have hw : W s t = SqrtInteriorModel.sw s t := rfl
  simp only [F, SqrtIntegratedShape.f, SqrtInteriorCauchy.signed, SqrtInteriorModel.parityMain,
    SqrtIntegratedKernelMeasurable.signedH, SqrtInteriorModel.signedH, sub_add_eq_sub_sub,
    hr, B_eq, hw, me_eq, x_eq, zeta_eq]

theorem error_eq (q : ℕ) [NeZero q] (a b s t : ℂ) :
    SqrtInteriorModel.error q a b s t =
      (∑ χ ∈ SqrtIntegratedKernelMeasurable.prim q, χ.LFunction a*(star χ).LFunction b /
        (χ.LFunction s*(star χ).LFunction t)) -
      (((SqrtIntegratedKernelMeasurable.prim q).card : ℂ)*zetaQ q (a+b)*Bq q a b s t +
        ((SqrtIntegratedKernelMeasurable.Me q 0 : ℂ) *
            SqrtIntegratedKernelMeasurable.X q 0 a * SqrtIntegratedKernelMeasurable.X q 0 b +
          (SqrtIntegratedKernelMeasurable.Me q 1 : ℂ) *
            SqrtIntegratedKernelMeasurable.X q 1 a * SqrtIntegratedKernelMeasurable.X q 1 b) *
          zetaQ q (2-a-b)*Bq q (1-b) (1-a) s t) := by
  simp only [SqrtInteriorModel.error, GouParityRecovery.ratio,
    AffineTransferMain.rawRegularized, AffineTransferMain.H, MulChar.star_eq_inv,
    B_eq, zeta_eq, me_eq, x_eq]
  rfl

end SqrtIntegratedBridge

open Filter Set Metric MeasureTheory
open scoped Topology

namespace SqrtIntegratedMeasurable

private theorem deriv_on {P : Type*} [MeasurableSpace P]
    {S : Set P} (hS : MeasurableSet S) {f : P → ℂ → ℂ}
    (hM : ∀ z : ℂ, Measurable (fun p => f p z))
    (hD : ∀ p ∈ S, DifferentiableAt ℂ (f p) 0) :
    Measurable (S.indicator (fun p => deriv (f p) 0)) := by
  let Q (z : ℂ) := S.indicator (fun p => (f p z - f p 0) / z)
  refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℂ))
    (f := Q) (fun z => (((hM z).sub (hM 0)).div_const z).indicator hS) ?_
  rw [tendsto_pi_nhds]
  intro p
  by_cases hp : p ∈ S
  · simpa only [Q, indicator_of_mem hp, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using (hD p hp).hasDerivAt.tendsto_slope_zero
  · simpa only [Q, indicator_of_notMem hp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℂ)) (𝓝[≠] (0 : ℂ)) (𝓝 0))

theorem mixed_on_of_deriv {P : Type*} [MeasurableSpace P]
    {S : Set P} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r) {f : P → ℂ → ℂ → ℂ}
    (hM : ∀ u v : ℂ, Measurable (fun p => f p u v))
    (hU : ∀ p ∈ S, ∀ v : ℂ, ‖v‖ < r → DifferentiableAt ℂ (fun u => f p u v) 0)
    (hD : ∀ p ∈ S,
      DifferentiableAt ℂ (fun v : ℂ => deriv (fun u : ℂ => f p u v) 0) 0) :
    Measurable (S.indicator (fun p =>
      deriv (fun v : ℂ => deriv (fun u : ℂ => f p u v) 0) 0)) := by
  classical
  let D (p : P) (v : ℂ) :=
    if ‖v‖ < r then S.indicator (fun p => deriv (fun u : ℂ => f p u v) 0) p else 0
  have hD₁ (v : ℂ) : Measurable (fun p => D p v) := by
    by_cases hv : ‖v‖ < r
    · simpa only [D, ite_eq_left hv] using
        deriv_on hS (fun u => hM u v) (fun p hp => hU p hp v hv)
    · simpa only [D, ite_eq_right hv] using (measurable_const : Measurable (fun _ : P => (0 : ℂ)))
  have hE (p : P) (hp : p ∈ S) : D p =ᶠ[𝓝 (0 : ℂ)] (fun v => deriv (fun u : ℂ => f p u v) 0) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with v hv
    simp only [D, ite_eq_left (mem_ball_zero_iff.mp hv), indicator_of_mem hp]
  have hd := deriv_on hS hD₁ (fun p hp => (hD p hp).congr_of_eventuallyEq (hE p hp))
  convert hd using 1
  funext p
  by_cases hp : p ∈ S
  · simp only [indicator_of_mem hp]
    exact (hE p hp).deriv_eq.symm
  · simp only [indicator_of_notMem hp]

/- The uniform convergence of complex difference quotients on the second disk
   follows the proof of AlpogeRouteRatiosSharpMixedCauchy (Apache-2.0). -/
/-- A smaller disk whose center can differ from the center of the given disk. -/
private theorem closedBall_subset_openDisk {z : ℂ} {s r : ℝ} (h : ‖z‖ + s < r) :
    closedBall z s ⊆ ball (0 : ℂ) r := by
  intro w hw
  rw [mem_ball_zero_iff]
  calc
    ‖w‖ = ‖z + (w - z)‖ := by rw [add_comm z, sub_add_cancel]
    _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + s := add_le_add (le_refl _) (mem_closedBall_iff_norm.mp hw)
    _ < r := h

/-- The first difference quotients have an error proportional to the step size, with a constant
depending only on the disk and the bound. Apply Cauchy to the second derivative, then apply the
mean value estimate to the first derivative and to the first-order Taylor remainder. -/
private theorem cauchy_diff_quotient_error {g : ℂ → ℂ} {r C : ℝ} {u : ℂ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hC : ∀ z ∈ ball 0 r, ‖g z‖ ≤ C)
    (hu : ‖u‖ < r / 4) (hu0 : u ≠ 0) :
    ‖(g u - g 0) / u - deriv g 0‖ ≤ (2 * C / (r / 2) ^ 2) * ‖u‖ := by
  let M := 2 * C / (r / 2) ^ 2
  let D := deriv g
  have hD : DifferentiableOn ℂ D (ball 0 r) :=
    (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have small (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) : ‖z‖ ≤ ‖u‖ := by
    simpa using mem_closedBall_iff_norm.mp hz
  have hzBall (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) : z ∈ ball (0 : ℂ) r :=
    mem_ball_zero_iff.mpr ((small z hz).trans_lt (by linarith))
  have second_bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) : ‖deriv D z‖ ≤ M := by
    have hsub : closedBall z (r / 2) ⊆ ball (0 : ℂ) r :=
      closedBall_subset_openDisk (by linarith [small z hz])
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (show 0 < r / 2 by positivity) (hg.diffContOnCl_ball hsub)
      (fun w hw => hC w (hsub (sphere_subset_closedBall hw)))
    simpa [M, D, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, Nat.factorial] using h
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) ‖u‖ := mem_closedBall_self (norm_nonneg _)
  have hstep : u ∈ closedBall (0 : ℂ) ‖u‖ := by simp
  have convexDisk : Convex ℝ (closedBall (0 : ℂ) ‖u‖) := convex_closedBall _ _
  have first_bound (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) :
      ‖D z - D 0‖ ≤ M * ‖u‖ := by
    have h := convexDisk.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hD.differentiableAt (isOpen_ball.mem_nhds (hzBall w hw)))
      second_bound hzero hz
    rw [sub_zero] at h
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self hr))
    exact h.trans (mul_le_mul_of_nonneg_left (small z hz) (by dsimp [M]; positivity))
  have hrem (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) ‖u‖) :
      HasDerivWithinAt (fun w : ℂ => g w - w * D 0) (D z - D 0)
        (closedBall (0 : ℂ) ‖u‖) z :=
    (((hg.differentiableAt (isOpen_ball.mem_nhds (hzBall z hz))).hasDerivAt).sub
      (by simpa using (hasDerivAt_id z).mul_const (D 0))).hasDerivWithinAt
  have h := convexDisk.norm_image_sub_le_of_norm_hasDerivWithin_le
    hrem first_bound hzero hstep
  simp only [zero_mul, sub_zero] at h
  have heq : (g u - g 0) / u - D 0 = (g u - u * D 0 - g 0) / u := by
    field_simp [hu0]
    ring
  change ‖(g u - g 0) / u - D 0‖ ≤ M * ‖u‖
  rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hu0)]
  exact h

theorem inner_deriv_differentiable {f : ℂ → ℂ → ℂ} {r C : ℝ} (hr : 0 < r)
    (hu : ∀ v : ℂ, ‖v‖ < r → DifferentiableOn ℂ (fun u => f u v) (ball 0 r))
    (hv : ∀ u : ℂ, ‖u‖ < r → DifferentiableOn ℂ (fun v => f u v) (ball 0 r))
    (hC : ∀ u v : ℂ, ‖u‖ < r → ‖v‖ < r → ‖f u v‖ ≤ C) :
    DifferentiableOn ℂ (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) (ball 0 r) := by
  let D := fun v : ℂ => deriv (fun u : ℂ => f u v) 0
  let Q := fun u v : ℂ => (f u v - f 0 v) / u
  let M := 2 * C / (r / 2) ^ 2
  have hsmall : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ‖u‖ < r / 4 := by
    have hball : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ball (0 : ℂ) (r / 4) :=
      ball_mem_nhds (0 : ℂ) (show 0 < r / 4 by linarith)
    exact hball.filter_mono nhdsWithin_le_nhds |>.mono fun _ hu => mem_ball_zero_iff.mp hu
  have hnonzero : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0 := self_mem_nhdsWithin
  have hlimit : TendstoUniformlyOn Q D (𝓝[≠] (0 : ℂ)) (ball (0 : ℂ) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcont : ContinuousAt (fun u : ℂ => M * ‖u‖) 0 :=
      continuousAt_const.mul continuous_norm.continuousAt
    have hε' : ∀ᶠ u in 𝓝[≠] (0 : ℂ), M * ‖u‖ < ε :=
      nhdsWithin_le_nhds (hcont.eventually_lt continuousAt_const (by simpa using hε))
    filter_upwards [hsmall, hnonzero, hε'] with u hur hu0 huε v hvb
    have hvnorm := mem_ball_zero_iff.mp hvb
    rw [dist_comm, dist_eq_norm]
    exact (cauchy_diff_quotient_error hr (hu v hvnorm)
      (fun z hz => hC z v (mem_ball_zero_iff.mp hz) hvnorm) hur hu0).trans_lt huε
  have hQ : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableOn ℂ (Q u) (ball (0 : ℂ) r) := by
    filter_upwards [hsmall] with u hur
    exact ((hv u (by linarith)).sub (hv 0 (by simpa using hr))).div_const u
  exact hlimit.tendstoLocallyUniformlyOn.differentiableOn hQ isOpen_ball

theorem mixed_on {P : Type*} [MeasurableSpace P]
    {S : Set P} (hS : MeasurableSet S) {r : ℝ} (hr : 0 < r) {f : P → ℂ → ℂ → ℂ}
    (hM : ∀ u v : ℂ, Measurable (fun p => f p u v))
    (hU : ∀ p ∈ S, ∀ v : ℂ, ‖v‖ < r →
      DifferentiableOn ℂ (fun u => f p u v) (ball 0 r))
    (hV : ∀ p ∈ S, ∀ u : ℂ, ‖u‖ < r →
      DifferentiableOn ℂ (fun v => f p u v) (ball 0 r))
    (hB : ∀ p ∈ S, ∃ C : ℝ, ∀ u v : ℂ, ‖u‖ < r → ‖v‖ < r → ‖f p u v‖ ≤ C) :
    Measurable (S.indicator (fun p =>
      deriv (fun v : ℂ => deriv (fun u : ℂ => f p u v) 0) 0)) := by
  apply mixed_on_of_deriv hS hr hM
  · intro p hp v hv
    exact (hU p hp v hv).differentiableAt (ball_mem_nhds (0 : ℂ) hr)
  · intro p hp
    obtain ⟨C, hC⟩ := hB p hp
    exact (inner_deriv_differentiable hr (hU p hp) (hV p hp) hC).differentiableAt
      (ball_mem_nhds (0 : ℂ) hr)

end SqrtIntegratedMeasurable

/- The integral estimate specializes the accepted Mathlib-based theorem
   Conjectures.Goldbach.AlpogeRouteRatiosMellinBoxAntidiagonalIntegral,
   verified in Goldbach commit 3fcf56d4bc8c00a625fab11325833d77a9040f6f. -/

namespace SqrtIntegratedMajorant

open MeasureTheory Set

def box (H : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ H ∧ |p.2| ≤ H}

noncomputable def weight (p : ℝ × ℝ) : ℝ :=
  (1 + |p.1|) ^ 2 * (1 + |p.2|) ^ 2 * Real.exp (-(5 / 4) * |p.1 + p.2|)

theorem box_measurable (H : ℝ) : MeasurableSet (box H) :=
  (isClosed_le continuous_fst.abs continuous_const).measurableSet.inter
    (isClosed_le continuous_snd.abs continuous_const).measurableSet

theorem weight_bound (H : ℝ) (hH : 0 ≤ H) :
    IntegrableOn weight (box H) ∧
      (∫ p in box H, weight p) ≤ (16 / 25) * ((1 + H) ^ 5 - 1) := by
  have h := Conjectures.Goldbach.AlpogeRouteRatiosMellinBoxAntidiagonalIntegral
    H (5 / 4) hH (by norm_num)
  refine ⟨h.1, ?_⟩
  have hc : (4 / (5 * (5 / 4)) : ℝ) = (16 / 25) := by norm_num
  have hb : (∫ p in box H, weight p) ≤ (4 / (5 * (5 / 4))) * ((1 + H) ^ 5 - 1) := h.2
  rw [hc] at hb
  exact hb

theorem compare (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) (G : ℝ × ℝ → ℝ)
    (hG : AEStronglyMeasurable G (volume.restrict (box H)))
    (hn : ∀ p ∈ box H, 0 ≤ G p) (hb : ∀ p ∈ box H, G p ≤ C * weight p) :
    IntegrableOn G (box H) ∧
      (∫ p in box H, G p) ≤ C * (16 / 25) * ((1 + H) ^ 5 - 1) := by
  have hw := weight_bound H hH
  have hi : IntegrableOn (fun p => C * weight p) (box H) := hw.1.const_mul C
  have hae : ∀ᵐ p ∂(volume.restrict (box H)), G p ≤ C * weight p := by
    filter_upwards [ae_restrict_mem (box_measurable H)] with p hp
    exact hb p hp
  have hig : IntegrableOn G (box H) := hi.mono' hG <| by
    filter_upwards [ae_restrict_mem (box_measurable H)] with p hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn p hp)] using hb p hp
  refine ⟨hig, ?_⟩
  calc
    _ ≤ ∫ p in box H, C * weight p := integral_mono_ae hig hi hae
    _ = C * ∫ p in box H, weight p := integral_const_mul _ _
    _ ≤ C * ((16 / 25) * ((1 + H) ^ 5 - 1)) := mul_le_mul_of_nonneg_left hw.2 hC
    _ = _ := (mul_assoc _ _ _).symm

end SqrtIntegratedMajorant

set_option maxHeartbeats 3000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinIntegratedInterior : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    GRH → ∀ (η C₀ C₁ B ω ε : ℝ), 0 < η → η ≤ 1/16 → 0 < C₀ → 0 < C₁ →
      0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 < ε → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      let A := C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
      let U := C₁*(q : ℝ)^11*(4+400*L)^10
      let point : ℝ → ℂ := fun y => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
      ∀ Height : ℝ, 0 ≤ Height → Height ≤ 90*L →
      let Box : Set (ℝ × ℝ) := {p | |p.1| ≤ Height ∧ |p.2| ≤ Height}
      (∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ Height → |t.im| ≤ Height →
        ∀ a b : ℂ, a.re = 1/2 → b.re = 1/2 → |a.im| ≤ 100*L → |b.im| ≤ 100*L →
          a+b ≠ 1 → ‖E q a b s t‖ ≤ A) →
      (∀ s t : ℂ, s.re = 1/2+η → t.re = 1/2+η → |s.im| ≤ Height → |t.im| ≤ Height →
        ∀ a b : ℂ, |a.re-1/2| ≤ 1/8 → |b.re-1/2| ≤ 1/8 →
          |a.im| ≤ 100*L → |b.im| ≤ 100*L → a+b ≠ 1 → ‖E q a b s t‖ ≤ U) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ η/4 →
        let δ := η+ρ
        let I := A^(1-8*δ)*U^(8*δ)*(max 1 (U/A))^(Real.sqrt 2/Real.cosh (36*Real.pi*L))
        let G := fun p : ℝ × ℝ =>
          ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (point p.1) (point p.2) u v) 0) 0‖
        MeasureTheory.IntegrableOn G Box ∧
          (∫ p in Box, G p) ≤ Real.exp 21/η * (64*(q : ℝ)^(-(3/2)*η)+1/8) *
            I/ρ^2 * (16/25) * ((1+Height)^5-1)) := by
  classical
  intro ζq Aq _Zq prim Me Xqe Hq _raw _cone _mainVal _RC invq Bq regularMain GRH R E sinc w W signedH signedR F
    hGRH η C₀ C₁ B ω ε hη hηmax hC₀ hC₁ hB hω hωmax hε q inst hq L A U point
    Height hHeight hmax Box hLeft hCoarse ρ hρ hρmax δ I G
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ L := by
    have hb := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ 2*(q:ℝ) by linarith [Real.exp_one_lt_three])
    simpa only [Real.log_exp, L] using hb
  have hL₀ : 0 ≤ L := by linarith
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  let C := Real.exp 21/η * (64*(q:ℝ)^(-(3/2)*η)+1/8) * I/ρ^2
  have hC : 0 ≤ C := by dsimp only [C, I]; positivity
  have hRe (y : ℝ) : (point y).re = 1/2+η := by simp [point, Complex.mul_re]
  have hIm (y : ℝ) : (point y).im = y := by simp [point, Complex.mul_im]
  have hSumIm (p : ℝ × ℝ) : (point p.1 + point p.2).im = p.1+p.2 := by simp [hIm]
  have hBox : MeasurableSet Box :=
    ((isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)).measurableSet
  have hboxEq : Box = SqrtIntegratedMajorant.box Height := rfl
  have hpRe (p : ℝ × ℝ) (hp : p ∈ Box) :
      |(point p.1).im| ≤ Height ∧ |(point p.2).im| ≤ Height := by
    simpa only [hIm] using (show |p.1| ≤ Height ∧ |p.2| ≤ Height from hp)
  have hpt (p : ℝ × ℝ) (hp : p ∈ Box) :
      G p ≤ C * SqrtIntegratedMajorant.weight p := by
    obtain ⟨hp₁, hp₂⟩ := hpRe p hp
    have he := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEffectiveInterior hGRH
      η C₀ C₁ B ω ε hη hηmax hC₀ hC₁ hB hω hωmax hε q hq (point p.1) (point p.2)
      (hRe _) (hRe _) (hp₁.trans hmax) (hp₂.trans hmax)
      (hLeft _ _ (hRe _) (hRe _) hp₁ hp₂)
      (hCoarse _ _ (hRe _) (hRe _) hp₁ hp₂) ρ hρ hρmax
    change G p ≤ C * (1+|(point p.1).im|)^2 * (1+|(point p.2).im|)^2 *
      Real.exp (-(5/4)*|(point p.1+point p.2).im|) at he
    rw [hIm, hIm, hSumIm] at he
    exact he.trans_eq (by unfold SqrtIntegratedMajorant.weight; ring)
  let f : (ℝ × ℝ) → ℂ → ℂ → ℂ := fun p u v => F q (point p.1) (point p.2) u v
  have hfEq (p : ℝ × ℝ) (u v : ℂ) :
      f p u v = SqrtIntegratedShape.f q (point p.1) (point p.2) u v := by
    exact SqrtIntegratedBridge.signed_eq q (point p.1) (point p.2) u v
  have hM (u v : ℂ) : Measurable (fun p => f p u v) := by
    have hpoint : Measurable point := by dsimp [point]; fun_prop
    exact SqrtIntegratedKernelMeasurable.measurable_F q
      (hpoint.comp measurable_fst) (hpoint.comp measurable_snd) measurable_const measurable_const
  have hUdiff (p : ℝ × ℝ) (_hp : p ∈ Box) (v : ℂ) (hv : ‖v‖ < ρ) :
      DifferentiableOn ℂ (fun u => f p u v) (Metric.ball 0 ρ) :=
    (SqrtInteriorCauchy.separately_left (SqrtInteriorModel.sw (point p.1) (point p.2)) hGRH q (by omega) hη hηmax hρmax (hRe _) (hRe _) hv).congr
      (fun u _ => hfEq p u v)
  have hVdiff (p : ℝ × ℝ) (_hp : p ∈ Box) (u : ℂ) (hu : ‖u‖ < ρ) :
      DifferentiableOn ℂ (fun v => f p u v) (Metric.ball 0 ρ) :=
    (SqrtInteriorCauchy.separately_right (SqrtInteriorModel.sw (point p.1) (point p.2)) hGRH q (by omega) hη hηmax hρmax (hRe _) (hRe _) hu).congr
      (fun v _ => hfEq p u v)
  have hbounded (p : ℝ × ℝ) (hp : p ∈ Box) :
      ∃ M : ℝ, ∀ u v : ℂ, ‖u‖ < ρ → ‖v‖ < ρ → ‖f p u v‖ ≤ M := by
    obtain ⟨hp₁, hp₂⟩ := hpRe p hp
    have hcoarse (a b : ℂ) (ha : |a.re-1/2| ≤ 1/8) (hb : |b.re-1/2| ≤ 1/8)
        (hai : |a.im| ≤ 100*L) (hbi : |b.im| ≤ 100*L) (hne : a+b ≠ 1) :
        ‖SqrtInteriorModel.error q a b (point p.1) (point p.2)‖ ≤ U := by
      have hbnd := hCoarse _ _ (hRe _) (hRe _) hp₁ hp₂ a b ha hb hai hbi hne
      rw [SqrtIntegratedBridge.error_eq]
      exact hbnd
    obtain ⟨M, hM⟩ := SqrtIntegratedShape.bounded q hq hη hηmax hρ hρmax hL hU
      (hRe _) (hRe _) (hp₁.trans hmax) (hp₂.trans hmax) hcoarse
    refine ⟨M, ?_⟩
    intro u v hu hv
    rw [hfEq]
    exact hM u v hu hv
  have hm := SqrtIntegratedMeasurable.mixed_on hBox hρ hM hUdiff hVdiff hbounded
  have hmG : Measurable (Box.indicator G) := by
    convert hm.norm using 1
    funext p
    by_cases hp : p ∈ Box <;> simp [Set.indicator, hp, G, f]
  have hG : AEStronglyMeasurable G (volume.restrict Box) := by
    apply hmG.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hBox] with p hp
    exact Set.indicator_of_mem hp _
  rw [hboxEq] at hG hpt ⊢
  exact SqrtIntegratedMajorant.compare Height C hHeight hC G hG (fun _ _ => norm_nonneg _) hpt
