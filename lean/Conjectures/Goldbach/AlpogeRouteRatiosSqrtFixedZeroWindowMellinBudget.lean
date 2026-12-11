import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveConductorCriticalThreshold.Threshold
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Kernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Moment
import Conjectures.Goldbach.AlpogeRoutePrimitiveConductorWeightedMaximum

/- The fixed-window tail uses WindowKernel.tail_term and WindowTail.sum_bound
from AlpogeRouteRatiosSqrtAnchoredZeroWindow, revision 01702f518, and the
zero-sum and Poisson identities from AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity,
revision ef983b7bc. The normalized conductor sum uses
AlpogeRoutePrimitiveConductorWeightedMaximum, revision 7bb6c1641, and
RatiosThreshold.conductor_support, revision 7ac6b3b38. -/

/- Uses the public anchored Hadamard identity, the Euler and Gamma estimates
of SqrtAnchoredZeroWindow at 01702f518, and the BacklundGammaPhase
digamma difference estimate from its ZetaZeroCountExplicit dependency. -/

namespace FixedZeroFullViaHadamard

open Complex Set MeasureTheory

abbrev GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

noncomputable def point (u y : ℝ) : ℂ := ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
noncomputable def G (z : ℂ) := deriv Complex.Gamma z / Complex.Gamma z
noncomputable def P (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ (-1 : ZMod q) = 1 then 0 else 1
noncomputable def M (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) :=
  (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
noncomputable def D (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) :=
  deriv χ.LFunction z / χ.LFunction z
noncomputable def K (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) :=
  (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
noncomputable def H (q : ℕ) := 30*Real.log (2*(q : ℝ))+60
noncomputable def full (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) :=
  D q χ (point η y)-D q χ (point (5/2) y)
private theorem point_re (u y : ℝ) : (point u y).re = 1/2+u := by simp [point]
private theorem point_im (u y : ℝ) : (point u y).im = y := by simp [point]

private theorem term_bound {η y γ : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16) (m : ℕ) :
    ‖(m : ℂ)*((point η y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)‖ ≤
      ((5/2 : ℝ)/η)*((m : ℝ)*(5/2)/((5/2)^2+(y-γ)^2)) := by
  let a := point η y - point 0 γ
  let b := point (5/2) y - point 0 γ
  have hsq (v : ℝ) : ‖point v y - point 0 γ‖^2 = v^2 + (y-γ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, point_re, point_im, add_zero]
    ring
  have ha : ‖a‖^2 = η^2+(y-γ)^2 := hsq η
  have hb : ‖b‖^2 = (5/2)^2+(y-γ)^2 := hsq (5/2)
  have hposA : 0 < ‖a‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg a)
    rw [hz] at ha
    nlinarith only [ha, sq_pos_of_pos hη, sq_nonneg (y-γ)]
  have hposB : 0 < ‖b‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg b)
    rw [hz] at hb
    nlinarith only [hb, sq_nonneg (y-γ)]
  have hcmp : η * ‖b‖ ≤ (5/2) * ‖a‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow, mul_pow, ha, hb]
    have hηsq : η^2 ≤ (5/2 : ℝ)^2 :=
      pow_le_pow_left₀ hη.le (by linarith) 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hηsq) (sq_nonneg (y-γ))]
  have hden : (η / (5/2)) * ((5/2)^2+(y-γ)^2) ≤ ‖a‖ * ‖b‖ := by
    have hs : (η/(5/2)) * ‖b‖ ≤ ‖a‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ)<5/2)]
      simpa only [mul_comm] using hcmp
    rw [← hb]
    simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_right hs (norm_nonneg b)
  have hab : a⁻¹-b⁻¹ = (b-a)/(a*b) := by
    field_simp [norm_pos_iff.mp hposA, norm_pos_iff.mp hposB]
  have hba : b-a = ((5/2-η:ℝ):ℂ) := by
    dsimp [a,b,point]
    push_cast
    ring
  change ‖(m:ℂ)*(a⁻¹-b⁻¹)‖ ≤ _
  rw [norm_mul, Complex.norm_natCast, hab, norm_div, hba, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 5/2-η), norm_mul]
  calc
    _ ≤ (m : ℝ) * ((5/2) / (‖a‖*‖b‖)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
        (Nat.cast_nonneg m)
    _ ≤ (m : ℝ) * ((5/2) / ((η/(5/2))*((5/2)^2+(y-γ)^2))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (Nat.cast_nonneg m)
    _ = _ := by
      have hR : 0 < (5/2 : ℝ)^2+(y-γ)^2 := by positivity
      field_simp [hη.ne', hR.ne']

private theorem gamma_correction (η y : ℝ) (a : ℂ) (ha : a = 0 ∨ a = 1)
    (hη : 0 < η) (hη' : η ≤ 1/16) :
    ‖(G ((point (5/2) y+a)/2)-G ((point η y+a)/2))/2‖ ≤ 5 := by
  let zA := (point (5/2) y+a)/2
  let zB := (point η y+a)/2
  have haR : 0 ≤ a.re := by rcases ha with h|h <;> simp [h]
  have hA : 1 ≤ zA.re := by
    simp only [zA, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hB : 1/4 ≤ zB.re := by
    simp only [zB, Complex.div_ofNat_re, Complex.add_re, point_re]
    linarith
  have hsA : 1 ≤ (zA+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith
  have hsB : 1 ≤ (zB+1).re := by simp only [Complex.add_re,Complex.one_re]; linarith
  have hz : zA + 1 - (zB + 1) = (((5/2-η)/2 : ℝ) : ℂ) := by
    dsimp only [zA,zB,point]
    push_cast
    ring
  have hnorm : ‖zA+1-(zB+1)‖ ≤ 5/4 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hs := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaPhase.norm_digamma_sub_le_of_re_ge
    (N := 1) le_rfl hsA hsB
  have hshift : ‖Complex.digamma (zA+1)-Complex.digamma (zB+1)‖ ≤ 5/2 := by
    linarith only [hs,hnorm]
  have hne (z : ℂ) (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
    intro he
    rw [he, Complex.neg_re, Complex.natCast_re] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hinv (z : ℂ) {b : ℝ} (hb : 0 < b) (hz : b ≤ z.re) : ‖z⁻¹‖ ≤ b⁻¹ := by
    have hn := hz.trans (Complex.re_le_norm z)
    rw [norm_inv]
    exact (inv_le_inv₀ (hb.trans_le hn) hb).2 hn
  have hiA : ‖zA⁻¹‖ ≤ 1 := by
    simpa only [inv_one] using hinv zA zero_lt_one hA
  have hiB : ‖zB⁻¹‖ ≤ 4 := by
    simpa only [show (1/4 : ℝ)⁻¹ = 4 by norm_num] using
      hinv zB (by norm_num : 0 < (1/4 : ℝ)) hB
  have he : Complex.digamma zA - Complex.digamma zB =
      (Complex.digamma (zA+1)-Complex.digamma (zB+1)) + zB⁻¹ - zA⁻¹ := by
    rw [Complex.digamma_apply_add_one _ (hne zA (by linarith)),
      Complex.digamma_apply_add_one _ (hne zB (by linarith))]
    ring
  change ‖(Complex.digamma zA - Complex.digamma zB)/2‖ ≤ _
  rw [he, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith only [hshift,hiA,hiB]

theorem full_bound (grh : GRH) (q : ℕ) [NeZero q] (hq : 25 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/16) (y : ℝ) (hy : |y| ≤ H q) :
    ‖full q χ η y‖ ≤ 12*Real.log (2*(q:ℝ))/η := by
  classical
  let L := Real.log (2*(q:ℝ))
  let k := K q χ η y
  let a := P q χ
  let z (γ : ℝ) := (M q χ γ : ℝ)*(5/2)/((5/2)^2+(y-γ)^2)
  have ha : a = 0 ∨ a = 1 := by dsimp [a,P]; split <;> simp
  have hqR : (25 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hL : 2 ≤ L := by
    have hexp : Real.exp 2 ≤ 2*(q:ℝ) := by
      calc
        _ = (Real.exp 1)^2 := by norm_num [← Real.exp_nat_mul]
        _ ≤ (3 : ℝ)^2 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
        _ ≤ _ := by linarith
    calc
      _ = Real.log (Real.exp 2) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) hexp
  have hcap : 2+5/2+|y| ≤ (2*(q:ℝ))^2 := by
    have hl := Real.log_le_self (show 0 ≤ 2*(q:ℝ) by positivity)
    have hsq := mul_nonneg (sub_nonneg.mpr hqR) hq0.le
    dsimp only [H] at hy
    nlinarith only [hl,hy,hsq,hqR]
  have hlogo := Real.log_le_log (by positivity : 0 < 2+5/2+|y|) hcap
  rw [Real.log_pow] at hlogo
  have hl' : Real.log ((q:ℝ)/Real.pi) ≤ L :=
    Real.log_le_log (by positivity) (by
      have hp := div_le_self hq0.le (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
      linarith)
  have hh := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    grh q (by omega) χ hχ η y hη
  have hA := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    grh q (by omega) χ hχ (5/2) y (by norm_num)
  have hk : Summable (fun γ => ‖k γ‖) := hh.1
  have hz : Summable z := hA.2.2.1
  have he :
      (∑' γ, z γ) = (D q χ (point (5/2) y)).re+Real.log ((q:ℝ)/Real.pi)/2+
        (G ((point (5/2) y+a)/2)).re/2 := hA.2.2.2
  have heuler : (D q χ (point (5/2) y)).re ≤ 2 :=
    WindowEuler.re_le χ _ (by rw [point_re]; norm_num)
  have hgam : (G ((point (5/2) y+a)/2)).re ≤ Real.log (2+5/2+|y|)+3 :=
    AnchoredWindowGamma.gamma_bound (5/2) y a (by norm_num) ha
  have hzL : (∑' γ, z γ) ≤ 4*L := by
    change Real.log (2+5/2+|y|) ≤ (2 : ℝ)*L at hlogo
    rw [he]
    linarith only [hL,hl',heuler,hgam,hlogo]
  have hksum : ‖∑' γ, k γ‖ ≤ 10*L/η := by
    calc
      _ ≤ ∑' γ, ‖k γ‖ := norm_tsum_le_tsum_norm hk
      _ ≤ ∑' γ, ((5/2 : ℝ)/η)*z γ :=
        hk.tsum_le_tsum (fun γ => term_bound hη hη' (M q χ γ)) (hz.mul_left _)
      _ = ((5/2 : ℝ)/η)*(∑' γ, z γ) := tsum_mul_left
      _ ≤ ((5/2 : ℝ)/η)*(4*L) := mul_le_mul_of_nonneg_left hzL (by positivity)
      _ = _ := by ring
  have hfull : full q χ η y = (∑' γ, k γ) +
      (G ((point (5/2) y+a)/2)-G ((point η y+a)/2))/2 := hh.2.1
  rw [hfull]
  refine (norm_add_le _ _).trans ((add_le_add hksum (gamma_correction η y a ha hη hη')).trans ?_)
  change _ ≤ 12*L/η
  apply (le_div_iff₀ hη).2
  have heq : (10*L/η) * η = 10*L := div_mul_cancel₀ _ hη.ne'
  rw [add_mul, heq]
  linarith

end FixedZeroFullViaHadamard

namespace FixedZeroPoint

open Complex

abbrev GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
  0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

noncomputable def point (u y : ℝ) : ℂ := ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
noncomputable def G (z : ℂ) := deriv Complex.Gamma z / Complex.Gamma z
noncomputable def P (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ (-1 : ZMod q) = 1 then 0 else 1
noncomputable def M (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) :=
  (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
noncomputable def D (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) :=
  deriv χ.LFunction z / χ.LFunction z
noncomputable def K (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) :=
  (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
noncomputable def H (q : ℕ) := 30*Real.log (2*(q : ℝ))+60
noncomputable def U (q : ℕ) (η : ℝ) := (2 : ℝ)^47*Real.sqrt (2*(q : ℝ))/η^2
noncomputable def full (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) :=
  D q χ (point η y)-D q χ (point (5/2) y)
noncomputable def trunc (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) : ℂ := by
  classical
  exact
    (G ((point (5/2) y+P q χ)/2)-G ((point η y+P q χ)/2))/2 +
    ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ H q+U q η
      then K q χ η y γ else 0

set_option maxHeartbeats 3000000 in
private theorem log_lower {q : ℕ} (hq : 25 ≤ q) : 1 ≤ Real.log (2*(q:ℝ)) := by
  have hqR : (25:ℝ) ≤ q := by exact_mod_cast hq
  rw [← Real.log_exp (1:ℝ)]
  exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])

set_option maxHeartbeats 3000000 in
theorem U_lower {q : ℕ} (hq : 25 ≤ q) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16) :
    20 ≤ U q η := by
  have hqR : (25:ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt : 1 ≤ Real.sqrt (2*(q:ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  unfold U
  apply (le_div_iff₀ (sq_pos_of_pos hη)).2
  nlinarith [mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ) ≤ 2^47),
    mul_nonneg hη.le (sub_nonneg.mpr hη')]

set_option maxHeartbeats 3000000 in
private theorem H_log_input {q : ℕ} (hq : 25 ≤ q) {y : ℝ} (hy : |y| ≤ H q) :
    2 + |y| ≤ (2*(q:ℝ))^2 - 1 := by
  have hqR : (25:ℝ) ≤ q := by exact_mod_cast hq
  have hl := Real.log_le_self (show 0 ≤ 2*(q:ℝ) by positivity)
  have hsq := mul_nonneg (sub_nonneg.mpr hqR) (show (0:ℝ) ≤ (q:ℝ) by positivity)
  dsimp [H] at hy
  nlinarith

set_option maxHeartbeats 3000000 in
private theorem large_log {q : ℕ} (hq : 25 ≤ q) {η y : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1/16) (hy : |y| ≤ H q) :
    4 + Real.log ((q:ℝ)*(2+U q η+|y|))/2 ≤ 4*Real.log (2*(q:ℝ))/η := by
  have hqR : (25:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hU := U_lower hq hη hη'
  have hU0 : 0 < U q η := by linarith
  have hL := log_lower hq
  have h₁ := Real.log_le_log hq0 (by linarith : (q:ℝ) ≤ 2*(q:ℝ))
  have hcap : 2+U q η+|y| ≤ (2*(q:ℝ))^2 * U q η := by
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ U q η by linarith)
      (show 0 ≤ (2*(q:ℝ))^2 - 1 by nlinarith)
    linarith [H_log_input hq hy]
  have h₂ := Real.log_le_log (show 0 < 2+U q η+|y| by positivity) hcap
  rw [Real.log_mul (by positivity) hU0.ne', Real.log_pow] at h₂
  norm_num at h₂
  have h₃ : Real.log (U q η) ≤ 47+Real.log (2*(q:ℝ))+2*η⁻¹ := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < η⁻¹ by positivity)
    rw [Real.log_inv] at hl
    unfold U
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity),
      Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hw : 4 + Real.log ((q:ℝ)*(2+U q η+|y|))/2 ≤
      55/2 + 2*Real.log (2*(q:ℝ)) + η⁻¹ := by
    rw [Real.log_mul hq0.ne' (by positivity)]
    linarith
  refine hw.trans ((le_div_iff₀ hη).2 ?_)
  have hmul : η⁻¹ * η = (1:ℝ) := inv_mul_cancel₀ hη.ne'
  nlinarith [mul_le_mul_of_nonneg_left hη' (show 0 ≤ Real.log (2*(q:ℝ)) by linarith)]

set_option maxHeartbeats 3000000 in
private theorem point_re (u y : ℝ) : (point u y).re = 1/2+u := by simp [point, Complex.mul_re]
set_option maxHeartbeats 3000000 in
private theorem point_im (u y : ℝ) : (point u y).im = y := by simp [point, Complex.mul_im]

set_option maxHeartbeats 3000000 in
theorem tail_bound (grh : GRH) (q : ℕ) [NeZero q] (hq : 25 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/16) (y : ℝ) (hy : |y| ≤ H q) :
    ‖full q χ η y-trunc q χ η y‖ ≤ 20*Real.log (2*(q:ℝ))/(η*U q η) := by
  classical
  let u := U q η
  let m := M q χ
  let k := K q χ η y
  let z (γ : ℝ) := (m γ : ℝ)*u/(u^2+(y-γ)^2)
  let a := P q χ
  let g : Set ℝ := {γ | χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ H q+u}
  have hu : 2 ≤ u := (by norm_num : (2:ℝ) ≤ 20).trans (U_lower hq hη hη')
  have hu0 : 0 < u := by linarith
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    grh q (by omega) χ hχ η y hη
  have t := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    grh q (by omega) χ hχ u y hu0
  have hk : Summable (fun γ => ‖k γ‖) := h.1
  have hx : full q χ η y = (∑' γ, k γ) +
      (G ((point (5/2) y+a)/2) - G ((point η y+a)/2))/2 := h.2.1
  have hz : Summable z := t.2.2.1
  have he : (∑' γ, z γ) = (D q χ (point u y)).re+Real.log ((q:ℝ)/Real.pi)/2+
      (G ((point u y+a)/2)).re/2 := t.2.2.2
  have hb (γ : ℝ) (hγ : γ ∉ g) : ‖k γ‖ ≤ (5/u)*z γ := by
    by_cases hn : χ.completedLFunction (point 0 γ) = 0
    · have hgap : u < |γ-y| := by
        by_contra! hnear
        apply hγ
        refine ⟨hn, ?_⟩
        calc |γ| = |(γ-y)+y| := by rw [sub_add_cancel]
          _ ≤ |γ-y|+|y| := abs_add_le _ _
          _ ≤ H q+u := by linarith
      exact WindowKernel.tail_term hη hη' hu hgap (m γ)
    · have hm : m γ = 0 := by simp [m, M, analyticOrderAt_eq_zero.mpr (Or.inr hn)]
      change ‖(m γ : ℂ)*_‖ ≤ (5/u)*z γ
      simp [z, hm]
  have htrunc : trunc q χ η y =
      (G ((point (5/2) y+a)/2) - G ((point η y+a)/2))/2 +
        ∑' γ : ℝ, @ite ℂ (γ ∈ g) (Classical.propDecidable _) (k γ) 0 := by
    unfold trunc
    apply congrArg ((G ((point (5/2) y+a)/2) - G ((point η y+a)/2))/2 + ·)
    apply tsum_congr
    intro γ
    by_cases hh : γ ∈ g
    · have hh' : χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ H q+u := hh
      exact (ite_eq_left hh').trans (ite_eq_left hh).symm
    · have hh' : ¬ (χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ H q+u) := hh
      exact (ite_eq_right hh').trans (ite_eq_right hh).symm
  rw [hx, htrunc, add_comm (∑' γ, k γ), add_sub_add_left_eq_sub]
  refine (WindowTail.sum_bound g k z (5/u) hk hz (by positivity)
    (fun γ => by dsimp [z]; positivity) hb).trans ?_
  have hd : (D q χ (point u y)).re ≤ 2 := by
    apply WindowEuler.re_le
    rw [point_re]
    linarith
  have ha : a = 0 ∨ a = 1 := by dsimp [a, P]; split <;> simp
  have hg : (G ((point u y+a)/2)).re ≤ Real.log (2+u+|y|)+3 :=
    AnchoredWindowGamma.gamma_bound u y a hu ha
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hl : Real.log ((q:ℝ)/Real.pi) ≤ Real.log (q:ℝ) :=
    Real.log_le_log (by positivity) (div_le_self hq0.le (by linarith [Real.pi_gt_three]))
  have hs : (∑' γ, z γ) ≤ 4*Real.log (2*(q:ℝ))/η := by
    refine le_trans ?_ (large_log hq hη hη' hy)
    rw [he, Real.log_mul hq0.ne' (by positivity)]
    linarith
  calc (5/u)*(∑' γ, z γ) ≤ (5/u)*(4*Real.log (2*(q:ℝ))/η) := by
        gcongr
    _ = _ := by change _ = 20*Real.log (2*(q:ℝ))/(η*u); field_simp [hη.ne', hu0.ne']; ring

set_option maxHeartbeats 3000000 in
theorem product_bound (grh : GRH) (q : ℕ) [NeZero q] (hq : 25 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/16) (y z : ℝ)
    (hy : |y| ≤ H q) (hz : |z| ≤ H q) :
    ‖full q χ η y*full q ψ η z-trunc q χ η y*trunc q ψ η z‖ ≤
        512*Real.log (2*(q:ℝ))^2/(η^2*U q η) := by
  let L := Real.log (2*(q:ℝ))
  let u := U q η
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans (log_lower hq)
  have hu := U_lower hq hη hη'
  have hu' : 0 < u := by change 20 ≤ u at hu; linarith
  have hA := FixedZeroFullViaHadamard.full_bound grh q hq χ hχ η hη hη' y hy
  have hB := FixedZeroFullViaHadamard.full_bound grh q hq ψ hψ η hη hη' z hz
  change ‖full q ψ η z‖ ≤ 12*L/η at hB
  have hAC := tail_bound grh q hq χ hχ η hη hη' y hy
  have hBD := tail_bound grh q hq ψ hψ η hη hη' z hz
  have hE : 20*L/(η*u) ≤ L/η := by
    rw [← div_div, mul_div_assoc]
    exact (div_le_iff₀ hu').2 (by
      rw [mul_comm (L/η) u]
      exact mul_le_mul_of_nonneg_right hu (by positivity))
  have hC : ‖trunc q χ η y‖ ≤ 13*L/η := by
    have e : trunc q χ η y = full q χ η y-(full q χ η y-trunc q χ η y) := by ring
    refine (congrArg norm e).le.trans ((norm_sub_le _ _).trans ?_)
    change ‖full q χ η y‖ ≤ 12*L/η at hA
    change ‖full q χ η y-trunc q χ η y‖ ≤ 20*L/(η*u) at hAC
    calc _ ≤ 12*L/η+L/η := add_le_add hA (hAC.trans hE)
      _ = _ := by ring
  have e : full q χ η y*full q ψ η z-trunc q χ η y*trunc q ψ η z =
      (full q χ η y-trunc q χ η y)*full q ψ η z +
        trunc q χ η y*(full q ψ η z-trunc q ψ η z) := by ring
  change _ ≤ 512*L^2/(η^2*u)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc _ ≤ (20*L/(η*u))*(12*L/η)+(13*L/η)*(20*L/(η*u)) := by gcongr
    _ = 500*L^2/(η^2*u) := by field_simp [hη.ne', hu'.ne']; ring
    _ ≤ _ := by gcongr; norm_num

end FixedZeroPoint

/- The polynomial majorant is AnchorExterior.W_bound and its product moments
are AnchorExteriorMoment.profile_integrable and profile_full in the verified
AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior proof, commit 828ad2dcf. -/

namespace FixedZeroKernel

open MeasureTheory Set
open AnchorExterior AnchorExteriorMoment

noncomputable section

def normKernel (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  ‖W (point η p.1) (point η p.2)‖

private theorem measurable_damp : Measurable damp := by
  have he : damp = fun x : ℝ =>
      ((Real.exp (20*(1-x))*Real.sinc (Real.pi*(x-1))^2 : ℝ) : ℂ) := by
    funext x
    by_cases hx : x = 1
    · subst x
      simp [damp,sinc]
    · simp only [damp,sinc,ite_eq_right hx,
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  rw [he]
  fun_prop

private theorem measurable_gamma {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hpos : ∀ p, 0 < (f p).re) : Measurable (fun p => Complex.Gamma (f p)) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro p
  have hn (n : ℕ) : f p ≠ -(n : ℂ) := by
    intro h
    have hh := hpos p
    rw [h, Complex.neg_re, Complex.natCast_re] at hh
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hh
  exact ContinuousAt.comp' (f := f) (x := p)
    (Complex.differentiableAt_Gamma _ hn).continuousAt hf.continuousAt

private theorem measurable_mellin : Measurable (fun z : ℂ => mellin damp z) := by
  have hj : Measurable (fun p : ℂ × ℝ => (p.2 : ℂ) ^ (p.1 - 1) * damp p.2) :=
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow
      (measurable_fst.sub measurable_const)).mul (measurable_damp.comp measurable_snd)
  have hm := (hj.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  simpa only [mellin, smul_eq_mul] using hm

private theorem normKernel_measurable {η : ℝ} (hη : 0 < η) : Measurable (normKernel η) := by
  let s : ℝ × ℝ → ℂ := fun p => point η p.1
  let t : ℝ × ℝ → ℂ := fun p => point η p.2
  have hs : Continuous s := by dsimp only [s, point]; fun_prop
  have ht : Continuous t := by dsimp only [t, point]; fun_prop
  have hsΓ := measurable_gamma (hs.add continuous_const)
    (f := fun p => s p + 1/2) (by
      intro p
      simp only [s, Complex.add_re, point_re, show (1/2 : ℂ).re = 1/2 by norm_num]
      linarith)
  have htΓ := measurable_gamma (ht.add continuous_const)
    (f := fun p => t p + 1/2) (by
      intro p
      simp only [t, Complex.add_re, point_re, show (1/2 : ℂ).re = 1/2 by norm_num]
      linarith)
  have hst : Continuous (fun p => s p + t p + 1) := (hs.add ht).add continuous_const
  have hstΓ := measurable_gamma hst (by
    intro p
    simp only [s,t,Complex.add_re,Complex.one_re,point_re]
    linarith)
  exact (((hsΓ.mul htΓ).div hstΓ).mul (measurable_mellin.comp hst.measurable)).norm

private def M (η : ℝ) (p : ℝ × ℝ) : ℝ :=
  amp η * (profile k (1,0) p.1 * profile k (1,0) p.2)

private theorem L0 : (0 : ℝ) ≤ ((1,0) : ℝ × ℝ).1 ∧ (0 : ℝ) ≤ ((1,0) : ℝ × ℝ).2 := by
  norm_num

private theorem M_integrable (η : ℝ) : Integrable (M η) := by
  have hp := profile_integrable k_pos L0
  exact (hp.mul_prod hp).const_mul _

private theorem normKernel_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16) (p : ℝ × ℝ) :
    normKernel η p ≤ M η p := by
  refine (W_bound η p.1 p.2 hη hη').trans_eq ?_
  simp only [M, profile, poly, zero_mul, add_zero, mul_one]
  ring

theorem kernel_integrable {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16) :
    Integrable (normKernel η) :=
  (M_integrable η).mono' (normKernel_measurable hη).aestronglyMeasurable
    (.of_forall fun p => by
      simpa only [normKernel, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        using (normKernel_le hη hη' p))

theorem kernel_budget {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16) :
    (∫ p : ℝ × ℝ, normKernel η p) / (2 * Real.pi)^2 ≤ (2 : ℝ)^24 := by
  have hexp : Real.exp 20 ≤ 500000000 := by
    calc
      _ = (Real.exp 1)^20 := by norm_num [← Real.exp_nat_mul]
      _ ≤ (272/100:ℝ)^20 :=
        pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ _ := by norm_num
  have hpow : (20 : ℝ)^(-2-2*η) ≤ (1/400 : ℝ) := by
    calc
      _ ≤ (20 : ℝ)^(-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 20), Real.rpow_ofNat]
  have hamp : amp η ≤ 1250000 := by
    unfold amp
    calc
      _ ≤ 500000000 * (1/400 : ℝ) :=
        mul_le_mul hexp hpow (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hM : (∫ p : ℝ × ℝ, M η p) = amp η * (2024/125 : ℝ)^2 := by
    change (∫ p : ℝ × ℝ, amp η * (profile k (1,0) p.1 * profile k (1,0) p.2)
      ∂(volume.prod volume)) = _
    rw [integral_const_mul, integral_prod_mul, profile_full k_pos L0]
    norm_num [tailA, k]
  have hbound : (∫ p : ℝ × ℝ, normKernel η p) ≤ (500000000 : ℝ) := by
    calc
      _ ≤ ∫ p : ℝ × ℝ, M η p :=
        integral_mono (kernel_integrable hη hη') (M_integrable η) (normKernel_le hη hη')
      _ = _ := hM
      _ ≤ 1250000 * (2024/125 : ℝ)^2 :=
        mul_le_mul_of_nonneg_right hamp (by positivity)
      _ ≤ _ := by norm_num
  have hπ : 36 ≤ (2 * Real.pi)^2 := by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
  rw [div_le_iff₀ (by positivity : 0 < (2 * Real.pi)^2)]
  calc
    _ ≤ (500000000 : ℝ) := hbound
    _ ≤ (2 : ℝ)^24 * 36 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hπ (by positivity)

end

end FixedZeroKernel

namespace FixedZeroAssembly

open Complex Set MeasureTheory Filter

noncomputable section

private def prim (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter fun χ => χ.IsPrimitive

/- The character count is the same totient comparison as in
AlpogeRouteRatiosSqrtMellinActualTail, revision 3f4d88d43. -/
private theorem card_prim (q : ℕ) [NeZero q] : (prim q).card ≤ q := by
  have h : (prim q).card ≤ Fintype.card (DirichletCharacter ℂ q) := Finset.card_le_univ _
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
  exact h.trans (Nat.totient_le q)

def conductor (q : ℕ) [NeZero q] (H : ℝ) (W : ℝ × ℝ → ℂ)
    (F T : DirichletCharacter ℂ q → ℝ → ℂ) : ℝ :=
  ∫ p : ℝ × ℝ in {p | |p.1| ≤ H ∧ |p.2| ≤ H},
    ‖W p * (∑ χ ∈ prim q, χ (-1 : ZMod q) *
      (F χ p.1 * F (star χ) p.2 - T χ p.1 * T (star χ) p.2))‖

theorem conductor_zero (q : ℕ) [NeZero q] (H : ℝ) (W : ℝ × ℝ → ℂ)
    (F T : DirichletCharacter ℂ q → ℝ → ℂ) (hprim : ∀ χ : DirichletCharacter ℂ q, ¬χ.IsPrimitive) :
    conductor q H W F T = 0 := by
  have he : prim q = ∅ := by
    ext χ
    simp [prim, hprim χ]
  simp [conductor, he]

theorem conductor_budget (q : ℕ) [NeZero q] (H : ℝ) (W : ℝ × ℝ → ℂ)
    (F T : DirichletCharacter ℂ q → ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hW : Integrable (fun p => ‖W p‖))
    (hBudget : (∫ p, ‖W p‖) / (2 * Real.pi)^2 ≤ (2 : ℝ)^24)
    (hprod : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ y z : ℝ,
      |y| ≤ H → |z| ≤ H → ‖F χ y * F (star χ) z - T χ y * T (star χ) z‖ ≤ C) :
    conductor q H W F T / (2 * Real.pi)^2 ≤ (2 : ℝ)^24 * (q : ℝ) * C := by
  let E : Set (ℝ × ℝ) := {p | |p.1| ≤ H ∧ |p.2| ≤ H}
  let S (p : ℝ × ℝ) := ∑ χ ∈ prim q, χ (-1 : ZMod q) *
    (F χ p.1 * F (star χ) p.2 - T χ p.1 * T (star χ) p.2)
  let c : ℝ := (q : ℝ) * C
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg q) hC
  have hE : MeasurableSet E := by
    exact (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).and
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const) |>.measurableSet
  have hS (p : ℝ × ℝ) (hp : p ∈ E) : ‖S p‖ ≤ c := by
    calc
      _ ≤ ∑ χ ∈ prim q, ‖χ (-1 : ZMod q) *
          (F χ p.1 * F (star χ) p.2 - T χ p.1 * T (star χ) p.2)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _χ ∈ prim q, C := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hχ' : χ.IsPrimitive := by
          classical
          exact (Finset.mem_filter.mp (show χ ∈ Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ q => ψ.IsPrimitive) from hχ)).2
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
          (hprod χ hχ' p.1 p.2 hp.1 hp.2)
      _ ≤ c := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_prim q) hC
  have hAE : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict E), ‖W p * S p‖ ≤ c * ‖W p‖ := by
    filter_upwards [ae_restrict_mem hE] with p hp
    rw [norm_mul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hS p hp) (norm_nonneg _)
  have hle : conductor q H W F T ≤ c * ∫ p : ℝ × ℝ, ‖W p‖ := by
    calc
      _ ≤ ∫ p : ℝ × ℝ in E, c * ‖W p‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hW.integrableOn.const_mul c) hAE
      _ ≤ ∫ p : ℝ × ℝ, c * ‖W p‖ :=
        setIntegral_le_integral (hW.const_mul c)
          (Eventually.of_forall fun _ => mul_nonneg hc (norm_nonneg _))
      _ = _ := integral_const_mul c _
  have hden : 0 < (2 * Real.pi)^2 := by positivity
  calc
    _ ≤ (c * ∫ p : ℝ × ℝ, ‖W p‖) / (2 * Real.pi)^2 := by
      exact div_le_div_of_nonneg_right hle hden.le
    _ = c * ((∫ p : ℝ × ℝ, ‖W p‖) / (2 * Real.pi)^2) := by ring
    _ ≤ c * (2 : ℝ)^24 := mul_le_mul_of_nonneg_left hBudget hc
    _ = _ := by dsimp [c]; ring

end
end FixedZeroAssembly

open Finset

namespace FixedZeroArithmetic

theorem log_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 128 * x ^ (1 / 8 : ℝ) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  let y := Real.log x / 16
  have hy : 0 ≤ y := by unfold y; positivity
  have hE : 2 * y ≤ Real.exp y := by
    nlinarith only [Real.quadratic_le_exp_of_nonneg hy, sq_nonneg (y - 1)]
  have heq : Real.exp y = x ^ (1 / 16 : ℝ) := by
    rw [Real.rpow_def_of_pos hx₀]
    congr 1
    unfold y
    ring
  have hlog : Real.log x ≤ 8 * x ^ (1 / 16 : ℝ) := by
    rw [heq] at hE
    unfold y at hE
    linarith
  calc
    _ ≤ (8 * x ^ (1 / 16 : ℝ)) ^ 2 := pow_le_pow_left₀ hl hlog 2
    _ = 64 * x ^ (1 / 8 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hx₀.le _)

theorem term_normalized {η : ℝ} (hη : 0 < η) {q : ℕ} (hq : 0 < q) {t : ℝ}
    (ht : t / (2 * Real.pi) ^ 2 ≤ (2 : ℝ) ^ 24 * (q : ℝ) *
      (512 * Real.log (2 * (q : ℝ)) ^ 2 /
        (η ^ 2 * ((2 : ℝ) ^ 47 * Real.sqrt (2 * (q : ℝ)) / η ^ 2)))) :
    t / (2 * Real.pi) ^ 2 ≤ (q : ℝ) ^ (5 / 8 : ℝ) / 128 := by
  let x : ℝ := 2 * (q : ℝ)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqx : (q : ℝ) ≤ x := by unfold x; linarith
  have hx₀ : 0 < x := hq₀.trans_le hqx
  have hx₁ : 1 ≤ x := hq₁.trans hqx
  have hηU : η ^ 2 * ((2 : ℝ) ^ 47 * Real.sqrt x / η ^ 2) = (2 : ℝ) ^ 47 * Real.sqrt x := by
    field_simp [hη.ne']
  have hpow : (q : ℝ) * (q : ℝ) ^ (-3 / 8 : ℝ) = (q : ℝ) ^ (5 / 8 : ℝ) := by
    calc
      _ = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-3 / 8 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hq₀]; norm_num
  calc
    _ ≤ (2 : ℝ) ^ 24 * (q : ℝ) * (512 * Real.log x ^ 2 / ((2 : ℝ) ^ 47 * Real.sqrt x)) := by
      change _ ≤ (2 : ℝ) ^ 24 * (q : ℝ) * (512 * Real.log x ^ 2 /
        (η ^ 2 * ((2 : ℝ) ^ 47 * Real.sqrt x / η ^ 2))) at ht
      rwa [hηU] at ht
    _ ≤ (2 : ℝ) ^ 24 * (q : ℝ) * (512 * (128 * x ^ (1 / 8 : ℝ)) /
        ((2 : ℝ) ^ 47 * Real.sqrt x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_sq_le hx₁) (by norm_num))
        (by positivity)
    _ = (q : ℝ) * x ^ (-3 / 8 : ℝ) / 128 := by
      rw [Real.sqrt_eq_rpow, show (-3 / 8 : ℝ) = 1 / 8 - 1 / 2 by norm_num, Real.rpow_sub hx₀]
      field_simp [(Real.rpow_pos_of_pos hx₀ (1 / 2)).ne']
      ring
    _ ≤ (q : ℝ) * (q : ℝ) ^ (-3 / 8 : ℝ) / 128 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hq₀ hqx (by norm_num)) hq₀.le) (by norm_num)
    _ = _ := by rw [hpow]

private theorem quarter_lower : (646 : ℝ) * 64 ≤ (4000000000000000000 : ℝ) ^ (1 / 4 : ℝ) := by
  apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp
  rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
    show ((646 : ℝ) * 64) ^ (4 : ℝ) = ((646 : ℝ) * 64) ^ (4 : ℕ) from Real.rpow_natCast _ 4]
  norm_num

private theorem budget_from_weighted {η : ℝ} (hηmax : η ≤ 1 / 16) {N : ℕ}
    (hN : 4000000000000000000 ≤ N) (term : ℕ → ℝ)
    (hzero : ∀ q ∈ N.divisors.filter (25 ≤ ·), q % 4 = 2 → term q = 0)
    (hp : ∀ q ∈ N.divisors.filter (25 ≤ ·), q % 4 ≠ 2 →
      term q / (2 * Real.pi) ^ 2 ≤ (q : ℝ) ^ (5 / 8 : ℝ) / 128)
    (hW : (N : ℝ) / (N.totient : ℝ) *
      (∑ q ∈ N.divisors.filter (fun q => q % 4 ≠ 2), ((q : ℝ) / (N : ℝ)) ^ (5 / 8 : ℝ)) ≤
        646 * ((N : ℝ) / 4000000000000000000) ^ (1 / 24 : ℝ)) :
    (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
      (∑ q ∈ N.divisors.filter (25 ≤ ·), term q) ≤ 1 / 8192 := by
  classical
  let B : ℝ := 4000000000000000000
  let Q := N.divisors.filter (25 ≤ ·)
  let R := N.divisors.filter (fun q => q % 4 ≠ 2)
  let S := Q.filter (fun q => q % 4 ≠ 2)
  let W := (N : ℝ) / (N.totient : ℝ) * ∑ q ∈ R, ((q : ℝ) / (N : ℝ)) ^ (5 / 8 : ℝ)
  have hBN : B ≤ (N : ℝ) := by unfold B; exact_mod_cast hN
  have hB₀ : 0 < B := by norm_num [B]
  have hN₀ : (0 : ℝ) < N := hB₀.trans_le hBN
  have hN₁ : (1 : ℝ) ≤ N := (by norm_num [B] : (1 : ℝ) ≤ B).trans hBN
  have hNnat : 0 < N := by exact_mod_cast hN₀
  have hφ : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr hNnat
  have hratio : 1 ≤ (N : ℝ) / B := (le_div_iff₀ hB₀).mpr (by simpa using hBN)
  have hS : S ⊆ R := fun q hq => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  have hzeroSum : (∑ q ∈ Q, term q / (2 * Real.pi) ^ 2) =
      ∑ q ∈ S, term q / (2 * Real.pi) ^ 2 := by
    calc
      _ = ∑ q ∈ Q, if q % 4 ≠ 2 then term q / (2 * Real.pi) ^ 2 else 0 := by
        apply sum_congr rfl
        intro q hq
        by_cases h : q % 4 = 2
        · simp [h, hzero q hq h]
        · simp [h]
      _ = _ := (Finset.sum_filter _ _).symm
  have hsum : (∑ q ∈ S, term q / (2 * Real.pi) ^ 2) ≤
      (∑ q ∈ R, (q : ℝ) ^ (5 / 8 : ℝ)) / 128 := by
    rw [sum_div]
    exact (sum_le_sum (fun q hq => hp q (mem_filter.mp hq).1 (mem_filter.mp hq).2)).trans
      (sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => by positivity))
  have hW_eq : (N : ℝ) ^ (2 * η) / (N.totient : ℝ) *
      ((∑ q ∈ R, (q : ℝ) ^ (5 / 8 : ℝ)) / 128) = (N : ℝ) ^ (2 * η + 5 / 8 - 1) / 128 * W := by
    unfold W
    have hd (q : ℕ) : ((q : ℝ) / (N : ℝ)) ^ (5 / 8 : ℝ) =
        (q : ℝ) ^ (5 / 8 : ℝ) / (N : ℝ) ^ (5 / 8 : ℝ) :=
      Real.div_rpow (Nat.cast_nonneg _) hN₀.le (5 / 8)
    simp_rw [hd]
    rw [← sum_div, Real.rpow_sub hN₀, Real.rpow_one, Real.rpow_add hN₀]
    field_simp [hN₀.ne', hφ.ne', (Real.rpow_pos_of_pos hN₀ (5 / 8)).ne']
  change (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * (∑ q ∈ Q, term q) ≤ _
  calc
    _ = (N : ℝ) ^ (2 * η) / (N.totient : ℝ) * (∑ q ∈ Q, term q / (2 * Real.pi) ^ 2) := by
      rw [← sum_div]
      ring
    _ ≤ (N : ℝ) ^ (2 * η) / (N.totient : ℝ) * ((∑ q ∈ R, (q : ℝ) ^ (5 / 8 : ℝ)) / 128) := by
      rw [hzeroSum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (N : ℝ) ^ (2 * η + 5 / 8 - 1) / 128 * W := hW_eq
    _ ≤ (N : ℝ) ^ (-1 / 4 : ℝ) / 128 * (646 * ((N : ℝ) / B) ^ (1 / 4 : ℝ)) := by
      have hNpow : (N : ℝ) ^ (2 * η + 5 / 8 - 1) ≤ (N : ℝ) ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
      have hW' : W ≤ 646 * ((N : ℝ) / B) ^ (1 / 4 : ℝ) := hW.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio (by norm_num)) (by norm_num))
      exact mul_le_mul (div_le_div_of_nonneg_right hNpow (by norm_num)) hW' (by
        unfold W
        positivity) (by positivity)
    _ = (646 / 128 : ℝ) / B ^ (1 / 4 : ℝ) := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hN₀.le,
        Real.div_rpow hN₀.le hB₀.le]
      field_simp [(Real.rpow_pos_of_pos hN₀ (1 / 4)).ne', (Real.rpow_pos_of_pos hB₀ (1 / 4)).ne']
    _ ≤ _ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hB₀ _)).mpr
      exact (by linarith [quarter_lower] : (646 / 128 : ℝ) ≤ (1 / 8192) *
        (4000000000000000000 : ℝ) ^ (1 / 4 : ℝ))

set_option maxRecDepth 8192 in
theorem budget {η : ℝ} (hηmax : η ≤ 1 / 16) {N : ℕ} (hN : 4000000000000000000 ≤ N)
    (term : ℕ → ℝ)
    (hzero : ∀ q ∈ N.divisors.filter (25 ≤ ·), q % 4 = 2 → term q = 0)
    (hp : ∀ q ∈ N.divisors.filter (25 ≤ ·), q % 4 ≠ 2 →
      term q / (2 * Real.pi) ^ 2 ≤ (q : ℝ) ^ (5 / 8 : ℝ) / 128) :
    (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
      (∑ q ∈ N.divisors.filter (25 ≤ ·), term q) ≤ 1 / 8192 := by
  apply budget_from_weighted hηmax hN term hzero hp
  have hn : 0 < N := by omega
  let X : ℝ := 4000000000000000000
  let M : ℕ := 1582490810678806828800
  let W (m : ℕ) (s : ℝ) := (m : ℝ) / (m.totient : ℝ) *
    ∑ q ∈ m.divisors.filter (fun q => q % 4 ≠ 2), ((q : ℝ) / (m : ℝ)) ^ s
  let K := W M (1 / 2) / ((M : ℝ) / X) ^ (1 / 24 : ℝ)
  have hw := Conjectures.Goldbach.AlpogeRoutePrimitiveConductorWeightedMaximum
  change (645 < K ∧ K < 646) ∧ ∀ m : ℕ, 0 < m → ∀ s : ℝ, 1 / 2 ≤ s →
    W m s ≤ K * ((m : ℝ) / X) ^ (1 / 24 : ℝ) at hw
  obtain ⟨⟨_, hK⟩, hall⟩ := hw
  have hK' : K ≤ 646 := le_of_lt hK
  have hr : 0 ≤ ((N : ℝ) / X) ^ (1 / 24 : ℝ) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg N) (by norm_num [X])) _
  refine (hall N hn (5 / 8) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_right hK' hr

end FixedZeroArithmetic

open MeasureTheory

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let U := fun (q : ℕ) (η : ℝ) => (2 : ℝ)^47*Real.sqrt (2*(q : ℝ))/η^2
    let full := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    let trunc := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ H q+U q η
          then K q χ η y γ else 0
    let term := fun (q : ℕ) [NeZero q] (η : ℝ) =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖W (point η p.1) (point η p.2) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) *
              (full q χ η p.1*full q (star χ) η p.2 -
                trunc q χ η p.1*trunc q (star χ) η p.2))‖
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N →
        (N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
          (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
            if hq : q = 0 then 0 else @term q ⟨hq⟩ η) ≤ 1/8192) := by
  classical
  intro GRH point G P M D K sinc w W H U full trunc term grh η hη hη' N hN
  refine FixedZeroArithmetic.budget hη' hN (fun q => if hq : q = 0 then 0 else @term q ⟨hq⟩ η) ?_ ?_
  · intro q hq hmod
    have hq25 : 25 ≤ q := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    let : NeZero q := ⟨hq0⟩
    rw [dite_eq_right hq0]
    change FixedZeroAssembly.conductor q (H q)
      (fun p => W (point η p.1) (point η p.2)) (fun χ y => full q χ η y)
      (fun χ y => trunc q χ η y) = 0
    exact FixedZeroAssembly.conductor_zero q _ _ _ _ (RatiosThreshold.conductor_support hmod)
  · intro q hq _
    have hq25 : 25 ≤ q := (Finset.mem_filter.mp hq).2
    have hqpos : 0 < q := by omega
    have hq0 : q ≠ 0 := hqpos.ne'
    let : NeZero q := ⟨hq0⟩
    rw [dite_eq_right hq0]
    apply FixedZeroArithmetic.term_normalized hη hqpos
    let C : ℝ := 512 * Real.log (2 * (q : ℝ))^2 / (η^2 * U q η)
    have hC : 0 ≤ C := by
      dsimp [C, U]
      positivity
    change FixedZeroAssembly.conductor q (H q)
      (fun p => W (point η p.1) (point η p.2)) (fun χ y => full q χ η y)
      (fun χ y => trunc q χ η y) / (2 * Real.pi)^2 ≤ (2 : ℝ)^24 * (q : ℝ) * C
    exact FixedZeroAssembly.conductor_budget q (H q) _ _ _ hC
      (FixedZeroKernel.kernel_integrable hη hη') (FixedZeroKernel.kernel_budget hη hη')
      (fun χ hχ y z hy hz => by
        have hstar : (star χ).IsPrimitive := by rw [MulChar.star_eq_inv]; exact hχ.inv
        exact FixedZeroPoint.product_bound grh q hq25 χ hχ (star χ) hstar η hη hη' y z hy hz)
