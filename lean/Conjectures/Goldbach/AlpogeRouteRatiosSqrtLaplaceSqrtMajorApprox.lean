import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

open AddCircle

namespace LaplaceMinorBridge

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def D (Y t : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
    (Real.exp (-(n : ℝ)/Y) : ℂ) * e (t*(n : ℝ))

theorem eq_series (Y t : ℝ) :
    D Y t = ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n *
      Real.exp (-(n : ℝ)/Y) : ℝ) : ℂ) *
        fourier (n : ℤ) (t : AddCircle (1 : ℝ)) := by
  unfold D
  apply tsum_congr
  intro n
  have hphase : e (t*(n : ℝ)) = fourier (n : ℤ) (t : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply]
    unfold e
    push_cast
    apply congrArg Complex.exp
    ring
  rw [hphase, Complex.ofReal_mul]

theorem summable_norm {Y : ℝ} (hY : 0 < Y) :
    Summable (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
      (Real.exp (-(n : ℝ)/Y) : ℂ)‖) := by
  have hgeo : Summable (fun n : ℕ => Real.exp (-(n : ℝ)/(2*Y))) := by
    simpa only [mul_neg, div_eq_mul_inv, neg_mul] using
      (Real.summable_exp_nat_mul_iff.mpr
        (neg_lt_zero.mpr (inv_pos.mpr (show 0 < 2*Y by positivity))))
  apply (hgeo.mul_left (2*Y)).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  have hΛ : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (by positivity))
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]
  let x : ℝ := (n : ℝ)/(2*Y)
  have hnx : (n : ℝ) = (2*Y)*x := by dsimp only [x]; field_simp
  have hx : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    _ ≤ (n : ℝ)*Real.exp (-(n : ℝ)/Y) := mul_le_mul_of_nonneg_right hΛ (Real.exp_pos _).le
    _ ≤ (2*Y)*(Real.exp x)*Real.exp (-(n : ℝ)/Y) := by
      exact mul_le_mul_of_nonneg_right (hnx ▸ mul_le_mul_of_nonneg_left hx
        (by positivity : 0 ≤ 2*Y)) (Real.exp_pos _).le
    _ = (2*Y)*Real.exp (-(n : ℝ)/(2*Y)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [x]
      ring

end LaplaceMinorBridge

namespace LaplaceMinorProfile

private noncomputable def den (Y b : ℝ) : ℂ :=
  ((Y⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (b : ℂ) * Complex.I

noncomputable def profile (Y : ℝ) (q : ℕ) (b : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ) / den Y b

private theorem num_le (q : ℕ) :
    ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ ≤
      1 / (q.totient : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rcases ArithmeticFunction.moebius_eq_or q with h | h | h <;> norm_num [h]

theorem norm_le_totient {Y : ℝ} {q : ℕ} (hY : 0 < Y) (hq : 0 < q) (b : ℝ) :
    ‖profile Y q b‖ ≤ Y / (q.totient : ℝ) := by
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hre : (den Y b).re = Y⁻¹ := by
    simp [den, Complex.mul_re, Complex.mul_im]
  have hlow : Y⁻¹ ≤ ‖den Y b‖ := by
    simpa only [hre, abs_of_nonneg (inv_nonneg.mpr hY.le)] using
      Complex.abs_re_le_norm (den Y b)
  rw [profile, norm_div]
  calc
    _ ≤ (1 / (q.totient : ℝ)) / ‖den Y b‖ :=
      div_le_div_of_nonneg_right (num_le q) (norm_nonneg _)
    _ ≤ (1 / (q.totient : ℝ)) / Y⁻¹ :=
      div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hY) hlow
    _ = _ := by field_simp

theorem norm_le_frequency {Y : ℝ} {q : ℕ} {b : ℝ} (_hY : 0 < Y) (hq : 0 < q)
    (hb : b ≠ 0) : ‖profile Y q b‖ ≤ 1 / |b| := by
  have hφ : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr hq
  have him : (den Y b).im = -(2 * Real.pi * b) := by
    simp [den, Complex.mul_re, Complex.mul_im]
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlow : |b| ≤ ‖den Y b‖ := by
    calc
      _ ≤ (2 * Real.pi) * |b| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (abs_nonneg b)
      _ = |(den Y b).im| := by
        rw [him, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      _ ≤ _ := Complex.abs_im_le_norm _
  have hn : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (q.totient : ℂ)‖ ≤ 1 :=
    (num_le q).trans ((div_le_one (zero_lt_one.trans_le hφ)).mpr hφ)
  rw [profile, norm_div]
  exact (div_le_div_of_nonneg_right hn (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left zero_le_one (abs_pos.mpr hb) hlow)

theorem bound {X Y C : ℝ} {q Q : ℕ} {b : ℝ}
    (hY : 0 < Y) (hYX : Y ≤ X) (hq : 0 < q) (hQ : 0 < Q) (hC : 0 < C)
    (hφ : (q : ℝ) / q.totient ≤ C * Real.sqrt q)
    (hminor : q ≤ Q → (Q : ℝ) / X < |b|) :
    ‖profile Y q b‖ ≤ (C+1) * (X / Real.sqrt Q) := by
  have hX : 0 < X := hY.trans_le hYX
  have hQR : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQs : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr hQR
  by_cases hqQ : q ≤ Q
  · have hb₁ := hminor hqQ
    have hb₀ : b ≠ 0 := abs_pos.mp ((div_pos hQR hX).trans hb₁)
    have hQsqrt : Real.sqrt (Q : ℝ) ≤ Q := by
      have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      exact Real.sqrt_le_self_iff.mpr (Or.inr hQone)
    calc
      _ ≤ 1 / |b| := norm_le_frequency hY hq hb₀
      _ ≤ 1 / ((Q : ℝ) / X) :=
        div_le_div_of_nonneg_left zero_le_one (div_pos hQR hX) hb₁.le
      _ = X / (Q : ℝ) := by field_simp
      _ ≤ X / Real.sqrt Q := div_le_div_of_nonneg_left hX.le hQs hQsqrt
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ C+1 by linarith) (by positivity : 0 ≤ X / Real.sqrt Q)
  · have hqs : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
    have hsq : Real.sqrt (Q : ℝ) ≤ Real.sqrt (q : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge hqQ))
    have hInv : 1 / (q.totient : ℝ) ≤ C / Real.sqrt q := by
      apply (le_div_iff₀ hqs).mpr
      apply (mul_le_mul_iff_right₀ hqs).mp
      calc
        _ = (Real.sqrt (q : ℝ))^2 / (q.totient : ℝ) := by ring
        _ = (q : ℝ) / (q.totient : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        _ ≤ C * Real.sqrt q := hφ
        _ = _ := mul_comm _ _
    calc
      _ ≤ Y / (q.totient : ℝ) := norm_le_totient hY hq b
      _ = Y * (1 / (q.totient : ℝ)) := by ring
      _ ≤ X * (C / Real.sqrt q) :=
        mul_le_mul hYX hInv (by positivity) hX.le
      _ = C * (X / Real.sqrt q) := by ring
      _ ≤ C * (X / Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hX.le hQs hsq) hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end LaplaceMinorProfile

namespace LaplaceMajorArcRange

theorem range {X v b : ℝ} {q : ℕ} (hLarge : 65536 ≤ X) (hv : 0 < v)
    (hvX : v ≤ X^(1/8 : ℝ)) (hq : 0 < q) (hqX : (q : ℝ) ≤ X^(1/10 : ℝ))
    (hb : |b| ≤ X^(1/5 : ℝ)/((q : ℝ)*X)) :
    let Y := X/(1+v)
    256 ≤ Y ∧ (q : ℝ) ≤ Real.sqrt Y ∧ |b| ≤ (2/Real.sqrt Y)/(q : ℝ) := by
  intro Y
  have hX : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h1v : 0 < 1+v := by positivity
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  let s := Real.sqrt X
  let a := Real.sqrt s
  have hs : 0 < s := Real.sqrt_pos.mpr hX
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hs256 : 256 ≤ s := by
    dsimp only [s]
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 256)]
    apply Real.sqrt_le_sqrt
    convert hLarge using 1
    norm_num
  have ha2 : 2 ≤ a := by
    dsimp only [a]
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hAeq : a = X^(1/4 : ℝ) := by
    dsimp only [a,s]
    simp_rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX.le]
    norm_num
  have hva : v ≤ a := hvX.trans (by rw [hAeq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hden : 1+v ≤ s := by
    have ha_sq : a^2 = s := Real.sq_sqrt hs.le
    have ha_prod := mul_nonneg (show 0 ≤ a-2 by linarith) (show 0 ≤ a+1 by positivity)
    nlinarith only [hva, ha_sq, ha_prod]
  have hsY : s ≤ Y := by
    unfold Y
    apply (le_div_iff₀ h1v).mpr
    exact (mul_le_mul_of_nonneg_left hden hs.le).trans_eq (by simpa only [← pow_two,s] using Real.sq_sqrt hX.le)
  have hy : 0 < Y := hs.trans_le hsY
  have hyX : Y ≤ X := by unfold Y; exact div_le_self hX.le (by linarith)
  have hqA : (q : ℝ) ≤ a := hqX.trans (by rw [hAeq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  refine ⟨hs256.trans hsY, hqA.trans (Real.sqrt_le_sqrt hsY), ?_⟩
  have hpow : X^(1/5 : ℝ) ≤ s := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  calc
    _ ≤ X^(1/5 : ℝ)/((q : ℝ)*X) := hb
    _ ≤ s/((q : ℝ)*X) := div_le_div_of_nonneg_right hpow (by positivity)
    _ = (1/s)/(q : ℝ) := by
      have hs_sq : s^2 = X := Real.sq_sqrt hX.le
      field_simp
      nlinarith only [hs_sq]
    _ ≤ (1/Real.sqrt Y)/(q : ℝ) := by
      apply div_le_div_of_nonneg_right _ hqR.le
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hy) (Real.sqrt_le_sqrt hyX)
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) hqR.le

theorem center {X b : ℝ} {q : ℕ} (hX1 : 1 ≤ X) (hq : 0 < q) (hqX : (q : ℝ) ≤ X^(1/10 : ℝ))
    (hb : |b| ≤ X^(1/5 : ℝ)/((q : ℝ)*X)) :
    (q : ℝ) ≤ Real.sqrt X ∧ |b| ≤ (2/Real.sqrt X)/(q : ℝ) := by
  have hX : 0 < X := zero_lt_one.trans_le hX1
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨hqX.trans ?_,?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hp : X^(1/5 : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  calc
    _ ≤ X^(1/5 : ℝ)/((q : ℝ)*X) := hb
    _ ≤ Real.sqrt X/((q : ℝ)*X) := div_le_div_of_nonneg_right hp (by positivity)
    _ = (1/Real.sqrt X)/(q : ℝ) := by field_simp; nlinarith only [Real.sq_sqrt hX.le]
    _ ≤ _ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) hqR.le

end LaplaceMajorArcRange

namespace LaplaceMajorEndpoints

open ArithmeticFunction LaplaceMinorBridge

noncomputable def a (X : ℝ) (n : ℕ) := vonMangoldt n * Real.exp (-(n : ℝ)/X)

noncomputable def A (X : ℝ) := ∑' n : ℕ, a X n

private theorem a_nonneg (X : ℝ) (n : ℕ) : 0 ≤ a X n := by unfold a; positivity

private theorem a_mono (n : ℕ) {X Y : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) : a Y n ≤ a X n := by
  unfold a
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  apply Real.exp_le_exp.mpr
  simp only [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hY hYX)

private theorem a_sum {X : ℝ} (hX : 0 < X) : Summable (a X) := by
  change Summable (fun n : ℕ => vonMangoldt n * Real.exp (-(n : ℝ)/X))
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
    Real.norm_of_nonneg (Real.exp_pos _).le] using LaplaceMinorBridge.summable_norm hX

theorem D_zero (X : ℝ) : D X 0 = (A X : ℂ) := by
  rw [A, Complex.ofReal_tsum, D]
  apply tsum_congr
  intro n
  simp [e, a]

theorem A_nonneg (X : ℝ) : 0 ≤ A X := tsum_nonneg (a_nonneg X)

theorem D_measurable (t : ℝ) : Measurable (fun Y : ℝ => D Y t) := by
  unfold D
  exact Measurable.tsum (fun n => by fun_prop)

private theorem series_term_norm (X t : ℝ) (n : ℕ) :
    ‖(a X n : ℂ)*e (t*(n : ℝ))‖ = a X n := by
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (a_nonneg X n)]

private theorem series (X t : ℝ) : D X t = ∑' n : ℕ, (a X n : ℂ)*e (t*(n : ℝ)) := by
  unfold D
  simp only [a, Complex.ofReal_mul]

private theorem norm_series_sum {X : ℝ} (hX : 0 < X) (t : ℝ) :
    Summable (fun n : ℕ => ‖(a X n : ℂ)*e (t*(n : ℝ))‖) := by
  simpa only [series_term_norm] using a_sum hX

theorem norm_D_le {X Y : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) (t : ℝ) : ‖D Y t‖ ≤ A X := by
  rw [series]
  refine (norm_tsum_le_tsum_norm (norm_series_sum hY t)).trans ?_
  simp only [series_term_norm, A]
  exact (a_sum hY).tsum_le_tsum (fun n => a_mono n hY hYX) (a_sum (hY.trans_le hYX))

theorem lipschitz_difference {X v : ℝ} (hX : 0 < X) (hv : 0 < v) (t : ℝ) :
    ‖D X t - D (X/(1+v)) t‖ ≤ (2*v)*A (2*X) := by
  let Y := X/(1+v)
  have hy : 0 < Y := by unfold Y; positivity
  let F (n : ℕ) : ℂ := (a X n : ℂ)*e (t*(n : ℝ))
  let G (n : ℕ) : ℂ := (a Y n : ℂ)*e (t*(n : ℝ))
  have hF := norm_series_sum hX t
  have hG := norm_series_sum hy t
  have hterm (n : ℕ) : ‖F n-G n‖ ≤ (2*v)*a (2*X) n := by
    let x := (n : ℝ)/X
    have hx : 0 ≤ x := by unfold x; positivity
    have hc : 0 ≤ 1-Real.exp (-(v*x)) := by
      have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv.le hx))
      linarith
    have hl : 1-Real.exp (-(v*x)) ≤ v*x := by linarith [Real.add_one_le_exp (-(v*x))]
    have hYexp : -(n : ℝ)/Y = -x+ -(v*x) := by
      unfold Y x
      field_simp
      ring
    have hDiff : a X n-a Y n = vonMangoldt n*Real.exp (-x)*(1-Real.exp (-(v*x))) := by
      unfold a
      rw [hYexp, Real.exp_add]
      simp only [x, neg_div]
      ring
    have h2 : x * Real.exp (-x) ≤ 2*Real.exp (-x/2) := by
      have he : x ≤ 2*Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
      calc
        _ ≤ (2*Real.exp (x/2))*Real.exp (-x) := mul_le_mul_of_nonneg_right he (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have ht : ‖F n-G n‖ = a X n-a Y n := by
      simp only [F, G]
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, e,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      rw [hDiff, Real.norm_of_nonneg (by positivity)]
    calc
      _ = a X n-a Y n := ht
      _ ≤ vonMangoldt n*Real.exp (-x)*(v*x) := by
        rw [hDiff]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (v*vonMangoldt n)*(x*Real.exp (-x)) := by ring
      _ ≤ (v*vonMangoldt n)*(2*Real.exp (-x/2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
        rw [a, show -(n : ℝ)/(2*X) = -x/2 by dsimp only [x]; ring]
        ring
  have hA := (a_sum (show 0 < 2*X by positivity)).mul_left (2*v)
  have hFG : Summable (fun n => ‖F n-G n‖) := hA.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  rw [series, series, ← hF.of_norm.tsum_sub hG.of_norm]
  exact (norm_tsum_le_tsum_norm hFG).trans
    ((hFG.tsum_le_tsum hterm hA).trans_eq (tsum_mul_left : _))

end LaplaceMajorEndpoints

namespace LaplaceMajorProfileBounds

open LaplaceMinorProfile

private noncomputable def denom (X b : ℝ) : ℂ :=
  ((X⁻¹ : ℝ) : ℂ)-2*(Real.pi : ℂ)*(b : ℂ)*Complex.I

theorem profile_norm {X : ℝ} (hX : 0 < X) {q : ℕ} (hq : 0 < q) (b : ℝ) :
    ‖profile X q b‖ ≤ X := by
  have hp : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (norm_le_totient hX hq b).trans (div_le_self hX.le hp)

theorem profile_difference {X v : ℝ} (hX : 0 < X) (hv : 0 < v) {q : ℕ} (hq : 0 < q) (b : ℝ) :
    ‖profile X q b-profile (X/(1+v)) q b‖ ≤ v*X := by
  let Y := X/(1+v)
  have hy : 0 < Y := by unfold Y; positivity
  have hYX : Y ≤ X := div_le_self hX.le (by linarith)
  have hdRe (Z : ℝ) : (denom Z b).re = Z⁻¹ := by
    simp [denom, Complex.mul_re, Complex.mul_im]
  have hden (Z : ℝ) (hZ : 0 < Z) : denom Z b ≠ 0 := by
    intro hz
    have hh := congrArg Complex.re hz
    rw [hdRe, Complex.zero_re] at hh
    exact (inv_pos.mpr hZ).ne' hh
  have hdiff : denom Y b-denom X b = ((v/X : ℝ) : ℂ) := by
    have hi : Y⁻¹-X⁻¹ = v/X := by
      unfold Y
      field_simp
      ring
    rw [← hi, Complex.ofReal_sub, denom, denom]
    ring
  have hEq : profile X q b-profile Y q b = ((v/X : ℝ) : ℂ)*profile X q b/(denom Y b) := by
    rw [← hdiff]
    let c : ℂ := (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)
    change c/denom X b-c/denom Y b = (denom Y b-denom X b)*(c/denom X b)/denom Y b
    field_simp [hden _ hX, hden _ hy]
  have hlow : Y⁻¹ ≤ ‖denom Y b‖ := (hdRe Y) ▸ Complex.re_le_norm (denom Y b)
  change ‖profile X q b-profile Y q b‖ ≤ v*X
  rw [hEq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((v/X)*X)/‖denom Y b‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (profile_norm hX hq b) (by positivity)) (norm_nonneg _)
    _ ≤ ((v/X)*X)/Y⁻¹ := div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hy) hlow
    _ = v*Y := by field_simp
    _ ≤ v*X := mul_le_mul_of_nonneg_left hYX hv.le

end LaplaceMajorProfileBounds

namespace LaplaceMajorSplit

open MeasureTheory Set

private theorem control {s : Set ℝ} (hs : MeasurableSet s) {G : ℝ → ℂ} (hG : Measurable G)
    (M p : ℝ) (hi : IntegrableOn (fun v : ℝ => v^p) s)
    (hb : ∀ v ∈ s, ‖G v‖ ≤ M*v^p) :
    IntegrableOn G s ∧ ‖∫ v in s, G v‖ ≤ M*(∫ v in s, v^p) := by
  have hm := hi.const_mul M
  have hg : IntegrableOn G s := hm.mono' hG.aestronglyMeasurable
    ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall hb))
  refine ⟨hg, (norm_integral_le_integral_norm _).trans ?_⟩
  have h := setIntegral_mono_on hg.norm hm hs hb
  rwa [integral_const_mul] at h

private theorem tail_integral (a : ℝ) (ha : 0 < a) :
    (∫ v in Ioi a, v^(-3/2 : ℝ)) = 2*a^(-1/2 : ℝ) := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-3/2 : ℝ) < -1) ha]
  norm_num [div_eq_mul_inv, mul_comm]

private theorem near_integral (a : ℝ) (ha : 0 < a) :
    (∫ v in Ioc (0 : ℝ) a, v^(-1/2 : ℝ)) = 2*a^(1/2 : ℝ) := by
  rw [← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl (by norm_num : -1 < (-1/2 : ℝ)))]
  norm_num [div_eq_mul_inv, mul_comm, Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0)]

theorem bound (X A B C : ℝ) (hX : 1 ≤ X) (_hA : 0 ≤ A) (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (F : ℝ → ℂ) (hF : Measurable F)
    (hsmall : ∀ v, 0 < v → ‖F v‖ ≤ A*v*X)
    (hbig : ∀ v, 0 < v → ‖F v‖ ≤ B*X)
    (hmid : ∀ v, X^(-1/8 : ℝ) ≤ v → v ≤ X^(1/8 : ℝ) → ‖F v‖ ≤ C*X^(7/8 : ℝ)) :
    IntegrableOn (fun v : ℝ => F v*((v^(-3/2 : ℝ) : ℝ) : ℂ)) (Ioi 0) ∧
      ‖∫ v in Ioi (0 : ℝ), F v*((v^(-3/2 : ℝ) : ℝ) : ℂ)‖ ≤
        (2*A+2*B+2*C)*X^(15/16 : ℝ) := by
  let a := X^(-1/8 : ℝ)
  let b := X^(1/8 : ℝ)
  let G (v : ℝ) := F v*((v^(-3/2 : ℝ) : ℝ) : ℂ)
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have ha : 0 < a := Real.rpow_pos_of_pos hX0 _
  have hb : 0 < b := Real.rpow_pos_of_pos hX0 _
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hG : Measurable G := by unfold G; fun_prop
  have normG (v : ℝ) (hv : 0 < v) : ‖G v‖ = ‖F v‖*v^(-3/2 : ℝ) := by
    unfold G
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _)]
  have hnear : IntegrableOn (fun v : ℝ => v^(-1/2 : ℝ)) (Ioc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hfar (c : ℝ) (hc : 0 < c) : IntegrableOn (fun v : ℝ => v^(-3/2 : ℝ)) (Ioi c) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hc
  obtain ⟨hi₀, hv₀⟩ := control measurableSet_Ioc hG (A*X) (-1/2) hnear (by
    intro v hv
    rw [normG v hv.1]
    have hp : v*v^(-3/2 : ℝ) = v^(-1/2 : ℝ) := by
      calc
        _ = v^(1 : ℝ)*v^(-3/2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hv.1]; norm_num
    calc
      _ ≤ (A*v*X)*v^(-3/2 : ℝ) :=
        mul_le_mul_of_nonneg_right (hsmall v hv.1) (Real.rpow_nonneg hv.1.le _)
      _ = (A*X)*(v*v^(-3/2 : ℝ)) := by ring
      _ = _ := by rw [hp])
  have hsub : Ioc a b ⊆ Ioi a := fun _ hv => hv.1
  obtain ⟨hi₁, hv₁⟩ := control measurableSet_Ioc hG (C*X^(7/8 : ℝ)) (-3/2)
    ((hfar a ha).mono_set hsub) (by
      intro v hv
      have hv0 := ha.trans hv.1
      rw [normG v hv0]
      exact mul_le_mul_of_nonneg_right (hmid v hv.1.le hv.2) (Real.rpow_nonneg hv0.le _))
  obtain ⟨hi₂, hv₂⟩ := control measurableSet_Ioi hG (B*X) (-3/2) (hfar b hb) (by
    intro v hv
    have hv0 := hb.trans hv
    rw [normG v hv0]
    exact mul_le_mul_of_nonneg_right (hbig v hv0) (Real.rpow_nonneg hv0.le _))
  have hmid_integral : (∫ v in Ioc a b, v^(-3/2 : ℝ)) ≤ 2*a^(-1/2 : ℝ) := by
    rw [← tail_integral a ha]
    refine setIntegral_mono_set (hfar a ha) ?_ (Filter.Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact Real.rpow_nonneg (ha.trans hv).le _
  have ha₀ : a^(1/2 : ℝ) = X^(-1/16 : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_mul hX0.le]
    norm_num
  have ha₁ : a^(-1/2 : ℝ) = X^(1/16 : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_mul hX0.le]
    norm_num
  have hb₂ : b^(-1/2 : ℝ) = X^(-1/16 : ℝ) := by
    dsimp [b]
    rw [← Real.rpow_mul hX0.le]
    norm_num
  have hX₀ : X*X^(-1/16 : ℝ) = X^(15/16 : ℝ) := by
    calc
      _ = X^(1 : ℝ)*X^(-1/16 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hX0]; norm_num
  have hX₁ : X^(7/8 : ℝ)*X^(1/16 : ℝ) = X^(15/16 : ℝ) := by
    rw [← Real.rpow_add hX0]
    norm_num
  have h₀ : ‖∫ v in Ioc 0 a, G v‖ ≤ 2*A*X^(15/16 : ℝ) := by
    refine hv₀.trans_eq ?_
    rw [near_integral a ha, ha₀, ← hX₀]
    ring
  have h₁ : ‖∫ v in Ioc a b, G v‖ ≤ 2*C*X^(15/16 : ℝ) := by
    refine (hv₁.trans (mul_le_mul_of_nonneg_left hmid_integral (by positivity))).trans_eq ?_
    rw [ha₁, ← hX₁]
    ring
  have h₂ : ‖∫ v in Ioi b, G v‖ ≤ 2*B*X^(15/16 : ℝ) := by
    refine hv₂.trans_eq ?_
    rw [tail_integral b hb, hb₂, ← hX₀]
    ring
  have hU₀ : Ioc (0 : ℝ) a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc ha.le hab
  have hi₀₁ : IntegrableOn G (Ioc 0 b) := by
    rw [← hU₀, integrableOn_union]
    exact ⟨hi₀, hi₁⟩
  have hU₁ : Ioc (0 : ℝ) b ∪ Ioi b = Ioi 0 := Ioc_union_Ioi_eq_Ioi hb.le
  refine ⟨by rw [← hU₁, integrableOn_union]; exact ⟨hi₀₁, hi₂⟩, ?_⟩
  have hd₀ : Disjoint (Ioc (0 : ℝ) a) (Ioc a b) := Set.disjoint_left.mpr
    (fun _ hv hw => not_lt_of_ge (Set.mem_Ioc.mp hv).2 (Set.mem_Ioc.mp hw).1)
  have hd₁ : Disjoint (Ioc (0 : ℝ) b) (Ioi b) := Set.disjoint_left.mpr
    (fun _ hv hw => not_lt_of_ge (Set.mem_Ioc.mp hv).2 hw)
  change ‖∫ v in Ioi (0 : ℝ), G v‖ ≤ _
  rw [← hU₁, setIntegral_union hd₁ measurableSet_Ioi hi₀₁ hi₂, ← hU₀,
    setIntegral_union hd₀ measurableSet_Ioc hi₀ hi₁]
  calc
    _ ≤ (‖∫ v in Ioc (0 : ℝ) a, G v‖ + ‖∫ v in Ioc a b, G v‖) +
        ‖∫ v in Ioi b, G v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2*A*X^(15/16 : ℝ) + 2*C*X^(15/16 : ℝ)) + 2*B*X^(15/16 : ℝ) := by
      exact add_le_add (add_le_add h₀ h₁) h₂
    _ = _ := by ring

end LaplaceMajorSplit

open Set MeasureTheory ArithmeticFunction

namespace LaplaceMajorDiscrete

noncomputable section

def e (v : ℝ) : ℂ := Complex.exp (((2*Real.pi*v : ℝ) : ℂ)*Complex.I)

def term (X t : ℝ) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ)*(Real.exp (-(n : ℝ)/X) : ℂ)*e (t*(n : ℝ))

def D (X t : ℝ) : ℂ := ∑' n : ℕ, term X t n

def W (X t : ℝ) : ℂ :=
  ∑' n : ℕ, ((Real.sqrt ((n : ℝ)/X)*vonMangoldt n*Real.exp (-(n : ℝ)/X) : ℝ) : ℂ)*
    e (t*(n : ℝ))

def K (u v : ℝ) : ℝ := (1-Real.exp (-u*v))*v^(-3/2 : ℝ)

private def amp (X : ℝ) (n : ℕ) : ℝ := vonMangoldt n*Real.exp (-(n : ℝ)/X)

private def atom (X t : ℝ) (n : ℕ) (v : ℝ) : ℂ :=
  term X t n * (K ((n : ℝ)/X) v : ℂ)

private theorem norm_term (X t : ℝ) (n : ℕ) : ‖term X t n‖ = amp X n := by
  unfold term amp e
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]

private theorem amp_le (X : ℝ) (n : ℕ) :
    amp X n ≤ (n : ℝ)*Real.exp (-(n : ℝ)/X) :=
  mul_le_mul_of_nonneg_right
    (vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))) (Real.exp_nonneg _)

private theorem base_summable {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => (n : ℝ)*Real.exp (-(n : ℝ)/X)) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul 1 (inv_pos.mpr hX)
  simpa only [pow_one, mul_comm, div_eq_mul_inv, neg_mul, mul_neg] using hs

theorem terms_summable {X : ℝ} (hX : 0 < X) (t : ℝ) : Summable (term X t) := by
  exact (base_summable hX).of_norm_bounded (fun n => (norm_term X t n).le.trans (amp_le X n))

private theorem weighted_summable {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℕ => Real.sqrt ((n : ℝ)/X)*amp X n) := by
  refine Summable.of_nonneg_of_le (fun n => by unfold amp; positivity) (fun n => ?_)
    (base_summable (show 0 < 2*X by positivity))
  have hs : Real.sqrt ((n : ℝ)/X) ≤ Real.exp ((n : ℝ)/X/2) := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt (by linarith [Real.add_one_le_exp ((n : ℝ)/X)])
  calc
    _ ≤ Real.exp ((n : ℝ)/X/2)*((n : ℝ)*Real.exp (-(n : ℝ)/X)) :=
      mul_le_mul hs (amp_le X n) (by unfold amp; positivity) (by positivity)
    _ = (n : ℝ)*Real.exp ((n : ℝ)/X/2 + -(n : ℝ)/X) := by rw [Real.exp_add]; ring
    _ = _ := by congr 2; ring

private theorem K_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ K u v := by
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hu hv)))) (Real.rpow_nonneg hv _)

private theorem atom_norm {X : ℝ} (hX : 0 < X) (t : ℝ) (n : ℕ) {v : ℝ} (hv : 0 < v) :
    ‖atom X t n v‖ = amp X n * K ((n : ℝ)/X) v := by
  rw [atom, norm_mul, norm_term, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (K_nonneg (div_nonneg (Nat.cast_nonneg _) hX.le) hv.le)]

private theorem sum_atom {X : ℝ} (hX : 0 < X) (t : ℝ) {v : ℝ} (hv : 0 < v) :
    (∑' n : ℕ, atom X t n v) =
      (D X t - D (X/(1+v)) t) * ((v^(-3/2 : ℝ) : ℝ) : ℂ) := by
  unfold D
  rw [← (terms_summable hX t).tsum_sub (terms_summable (by positivity) t),
    ← tsum_mul_right]
  apply tsum_congr
  intro n
  have harg : -(n : ℝ)/(X/(1+v)) = -(n : ℝ)/X + -(((n : ℝ)/X)*v) := by
    rw [div_div_eq_mul_div]
    ring
  unfold atom K term
  rw [harg, Real.exp_add]
  push_cast
  ring

theorem discrete {X : ℝ} (hX : 0 < X) (t : ℝ)
    (hK : ∀ u : ℝ, 0 ≤ u → IntegrableOn (K u) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), K u v) = 2*Real.sqrt Real.pi*Real.sqrt u) :
    W X t = (∫ v in Ioi (0 : ℝ), (D X t - D (X/(1+v)) t) *
      ((v^(-3/2 : ℝ) : ℝ) : ℂ)) / (2*(Real.sqrt Real.pi : ℂ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let C := 2*(Real.sqrt Real.pi)
  have hN (n : ℕ) : 0 ≤ (n : ℝ)/X := div_nonneg (Nat.cast_nonneg n) hX.le
  have hF (n : ℕ) : Integrable (atom X t n) μ :=
    ((hK _ (hN n)).1.ofReal (𝕜 := ℂ)).const_mul _
  have hnorm (n : ℕ) : (∫ v, ‖atom X t n v‖ ∂μ) =
      C * (Real.sqrt ((n : ℝ)/X) * amp X n) := by
    calc
      _ = ∫ v, amp X n * K ((n : ℝ)/X) v ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
        exact atom_norm hX t n hv
      _ = _ := by
        rw [integral_const_mul]
        change amp X n * (∫ v in Ioi (0 : ℝ), K ((n : ℝ)/X) v) = _
        rw [(hK _ (hN n)).2]
        unfold C
        ring
  have hs : Summable (fun n => ∫ v, ‖atom X t n v‖ ∂μ) :=
    ((weighted_summable hX).mul_left C).congr (fun n => (hnorm n).symm)
  have heval (n : ℕ) : (∫ v, atom X t n v ∂μ) =
      (2*(Real.sqrt Real.pi : ℂ)) *
        (((Real.sqrt ((n : ℝ)/X)*vonMangoldt n*Real.exp (-(n : ℝ)/X) : ℝ) : ℂ)*
          e (t*(n : ℝ))) := by
    unfold atom
    rw [integral_const_mul, integral_complex_ofReal]
    change term X t n * ((∫ v in Ioi (0 : ℝ), K ((n : ℝ)/X) v : ℝ) : ℂ) = _
    rw [(hK _ (hN n)).2]
    unfold term
    push_cast
    ring
  have hC : 2*(Real.sqrt Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  apply (eq_div_iff hC).mpr
  rw [mul_comm, W, ← tsum_mul_left]
  calc
    _ = ∑' n : ℕ, ∫ v, atom X t n v ∂μ := tsum_congr fun n => (heval n).symm
    _ = ∫ v, (∑' n : ℕ, atom X t n v) ∂μ := integral_tsum_of_summable_integral_norm hF hs
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with v hv
      exact sum_atom hX t hv

end

end LaplaceMajorDiscrete

open Set MeasureTheory

namespace LaplaceMajorContinuous

noncomputable def phase (b : ℝ) : ℂ := ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I

noncomputable def e (b : ℝ) : ℂ := Complex.exp (phase b)

noncomputable def V (b : ℝ) : ℂ :=
  ((Real.sqrt Real.pi/2 : ℝ) : ℂ) * (1-phase b)^((-(3/2 : ℝ)) : ℂ)

noncomputable def M (X : ℝ) (q : ℕ) (b : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)*V (X*b)

noncomputable def majorProfile (X : ℝ) (q : ℕ) (b : ℝ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)/
    (((X⁻¹ : ℝ) : ℂ) - 2*(Real.pi : ℂ)*(b : ℂ)*Complex.I)

noncomputable def K (u v : ℝ) : ℝ := (1-Real.exp (-u*v))*v^(-3/2 : ℝ)

def HalfPower : Prop :=
  ∀ u : ℝ, 0 ≤ u →
    IntegrableOn (K u) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), K u v) = 2*Real.sqrt Real.pi*Real.sqrt u

def GammaProfile : Prop :=
  ∀ b : ℝ, V b = ∫ u : ℝ in Ioi (0 : ℝ),
    ((Real.sqrt u*Real.exp (-u) : ℝ) : ℂ)*e (b*u)

private noncomputable def base (b a : ℝ) : ℂ := ((a : ℂ)-phase b)⁻¹

private noncomputable def laplace (a b u : ℝ) : ℂ :=
  (Real.exp (-(a*u)) : ℂ)*e (b*u)

private theorem laplace_int (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (laplace a b) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), laplace a b u) = base b a := by
  let c : ℂ := (a : ℂ)-phase b
  have hc : 0 < c.re := by
    simpa [c, phase, Complex.mul_re] using ha
  have he : laplace a b = fun u : ℝ => Complex.exp (-c*u) := by
    funext u
    unfold laplace e
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    apply congrArg Complex.exp
    unfold c phase
    push_cast
    ring
  have hn : (-c).re < 0 := by simpa only [Complex.neg_re, neg_lt_zero] using hc
  rw [he]
  refine ⟨integrableOn_exp_mul_complex_Ioi hn 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hn 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, neg_div_neg_eq, one_div]
  rfl

private theorem norm_laplace (a b u : ℝ) : ‖laplace a b u‖ = Real.exp (-(a*u)) := by
  rw [laplace, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), e, phase, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem K_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ K u v := by
  exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hv))) (Real.rpow_nonneg hv _)

private noncomputable def pair (b u v : ℝ) : ℂ := (K u v : ℂ)*laplace 1 b u

set_option maxHeartbeats 1200000 in
private theorem integrable_pair (hHalf : HalfPower) (b : ℝ) :
    Integrable (Function.uncurry (pair b))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hm : Measurable (Function.uncurry (pair b)) := by
    change Measurable (fun p : ℝ × ℝ => pair b p.1 p.2)
    unfold pair K laplace e phase
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with u hu
    have hK : Integrable (fun v : ℝ => (K u v : ℂ)) ν := (hHalf u hu.le).1.ofReal
    change Integrable (fun v : ℝ => (K u v : ℂ)*laplace 1 b u) ν
    exact hK.mul_const _
  · have hreal : IntegrableOn (fun u : ℝ => Real.sqrt u*Real.exp (-u)) (Ioi 0) := by
      have h := Real.GammaIntegral_convergent (s := 3/2) (by norm_num)
      simpa only [show (3/2:ℝ)-1=1/2 by norm_num, ← Real.sqrt_eq_rpow, mul_comm] using h
    refine (hreal.const_mul (2*Real.sqrt Real.pi)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with u hu
    have hval := (hHalf u hu.le).2
    change (2*Real.sqrt Real.pi)*(Real.sqrt u*Real.exp (-u)) =
      (∫ v, ‖pair b u v‖ ∂ν)
    rw [show (2*Real.sqrt Real.pi) * (Real.sqrt u*Real.exp (-u)) =
      (2*Real.sqrt Real.pi*Real.sqrt u)*Real.exp (-u) by ring, ← hval, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with v hv
    rw [pair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K_nonneg hu.le hv.le),
      norm_laplace, one_mul]

private theorem row_eq (hHalf : HalfPower) (b u : ℝ) (hu : 0 < u) :
    (∫ v in Ioi (0 : ℝ), pair b u v) =
      (2*(Real.sqrt Real.pi : ℂ)) *
        ((Real.sqrt u*Real.exp (-u) : ℝ) : ℂ)*e (b*u) := by
  simp only [pair, integral_mul_const, integral_complex_ofReal]
  rw [(hHalf u hu.le).2, laplace, one_mul]
  push_cast
  ring

private theorem col_eq (b v : ℝ) (hv : 0 < v) :
    (∫ u in Ioi (0 : ℝ), pair b u v) =
      (base b 1-base b (1+v))*((v^(-3/2 : ℝ) : ℝ) : ℂ) := by
  have he (u : ℝ) : pair b u v =
      (laplace 1 b u-laplace (1+v) b u)*((v^(-3/2 : ℝ) : ℝ) : ℂ) := by
    unfold pair K laplace
    push_cast
    rw [show -((1+(v:ℂ))*(u:ℂ)) = -(u:ℂ)*(v:ℂ)+ -(1*(u:ℂ)) by ring,
      Complex.exp_add]
    ring
  simp_rw [he]
  rw [integral_mul_const, integral_sub (laplace_int 1 b one_pos).1
    (laplace_int (1+v) b (by linarith)).1, (laplace_int 1 b one_pos).2,
    (laplace_int (1+v) b (by linarith)).2]

private theorem profile_reparam (X : ℝ) (hX : 0 < X) (q : ℕ) (b a : ℝ) :
    majorProfile (X/a) q b =
      ((ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)) * base (X*b) a := by
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hd : ((((X/a)⁻¹ : ℝ) : ℂ) - 2*(Real.pi : ℂ)*(b : ℂ)*Complex.I) =
      (X : ℂ)⁻¹*((a : ℂ)-phase (X*b)) := by
    unfold phase
    rw [inv_div]
    push_cast
    field_simp
  rw [majorProfile, hd, div_eq_mul_inv _ ((X : ℂ)⁻¹ * _), mul_inv_rev, inv_inv, base]
  ring

theorem profile_eq (hHalf : HalfPower) (hGamma : GammaProfile)
    (X : ℝ) (hX : 0 < X) (q : ℕ) (b : ℝ) :
    IntegrableOn (fun v : ℝ => (majorProfile X q b-majorProfile (X/(1+v)) q b) *
      ((v^(-3/2 : ℝ) : ℝ) : ℂ)) (Ioi 0) ∧
    M X q b = (∫ v in Ioi (0 : ℝ),
      (majorProfile X q b-majorProfile (X/(1+v)) q b) *
        ((v^(-3/2 : ℝ) : ℝ) : ℂ)) / (2*(Real.sqrt Real.pi : ℂ)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let c : ℂ := (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)
  let γ := X*b
  let A : ℂ := 2*(Real.sqrt Real.pi : ℂ)
  have hA : A ≠ 0 := mul_ne_zero (by norm_num) (by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hp := integrable_pair hHalf γ
  have hcol : (fun v : ℝ => c*(∫ u, pair γ u v ∂ν)) =ᵐ[ν]
      fun v : ℝ => (majorProfile X q b-majorProfile (X/(1+v)) q b) *
        ((v^(-3/2 : ℝ) : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with v hv
    change c*(∫ u in Ioi (0 : ℝ), pair γ u v) = _
    rw [col_eq γ v hv, show majorProfile X q b = c*base γ 1 by
      simpa only [div_one] using profile_reparam X hX q b 1, profile_reparam X hX q b (1+v)]
    change c*((base γ 1-base γ (1+v))*_) = (c*base γ 1-c*base γ (1+v))*_
    ring
  refine ⟨(hp.integral_prod_right.const_mul c).congr hcol, ?_⟩
  apply (eq_div_iff hA).mpr
  change c*V γ*A = _
  symm
  calc
    _ = ∫ v, c*(∫ u, pair γ u v ∂ν) ∂ν := (integral_congr_ae hcol).symm
    _ = c*(∫ v, (∫ u, pair γ u v ∂ν) ∂ν) := integral_const_mul _ _
    _ = c*(∫ u, (∫ v, pair γ u v ∂ν) ∂ν) := by rw [integral_integral_swap hp]
    _ = c*(∫ u, A*((Real.sqrt u*Real.exp (-u) : ℝ) : ℂ)*e (γ*u) ∂ν) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with u hu
      exact row_eq hHalf γ u hu
    _ = _ := by
      simp_rw [mul_assoc, integral_const_mul]
      rw [← hGamma γ]
      ring

end LaplaceMajorContinuous

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ =>
      ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*(1-((2*Real.pi*b : ℝ) : ℂ)*Complex.I)^((-(3/2 : ℝ)) : ℂ)
    let M := fun (X : ℝ) (q : ℕ) (b : ℝ) =>
      (ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)*(X : ℂ)*V (X*b)
    let w := fun (X : ℝ) (n : ℕ) =>
      (Real.sqrt ((n : ℝ)/X)*ArithmeticFunction.vonMangoldt n*Real.exp (-(n : ℝ)/X) : ℂ)
    let W := fun (X t : ℝ) => ∑' n : ℕ, w X n*e (t*(n : ℝ))
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (q a : ℕ) (b : ℝ),
      256 ≤ X → 0 < q → a.Coprime q → (q : ℝ) ≤ X^(1/10 : ℝ) →
      |b| ≤ X^(1/5 : ℝ)/((q : ℝ)*X) →
      ‖W X ((a : ℝ)/(q : ℝ)+b)-M X q b‖ ≤ C*X^(15/16 : ℝ)) := by
  classical
  intro _ _ M _ W hGRH
  obtain ⟨Ce,hCe,hErr⟩ := GoldbachDensity.rational_arc_error hGRH (by norm_num : (0:ℝ)<1/8)
  let massC := Ce+1
  let A := 4*massC+1
  let B := 2*(massC+1)
  let C := 2*Ce+B*(65536 : ℝ)^(1/8 : ℝ)
  have hmassC : 0 < massC := by unfold massC; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*A+2*B+2*C, by positivity, ?_⟩
  have err (Z : ℝ) (q a : ℕ) (b : ℝ) (hZ : 256 ≤ Z) (hq : 0 < q) (ha : a.Coprime q)
      (hqZ : (q : ℝ) ≤ Real.sqrt Z) (hbZ : |b| ≤ (2/Real.sqrt Z)/(q : ℝ)) :
      ‖LaplaceMinorBridge.D Z ((a : ℝ)/(q : ℝ)+b) - LaplaceMinorProfile.profile Z q b‖ ≤ Ce*Z^(7/8 : ℝ) := by
    have h := hErr Z (q,a) b hZ hq ha hqZ hbZ
    have he (t : ℝ) : LaplaceMinorBridge.D Z t = GoldbachDensityCircle.positiveFrequencySeries
        (GoldbachDensityCircle.mangoldtWeight Z) (t : AddCircle (1 : ℝ)) := LaplaceMinorBridge.eq_series Z t
    rw [he, add_comm (↑a/↑q : ℝ) b]
    norm_num at h ⊢
    exact h
  have hMass (Z : ℝ) (hZ : 256 ≤ Z) : LaplaceMajorEndpoints.A Z ≤ massC*Z := by
    have hZ0 : 0 < Z := by linarith
    have hZ1 : 1 ≤ Z := by linarith
    have hroot : (1 : ℝ) ≤ Real.sqrt Z := by
      simpa using Real.sqrt_le_sqrt hZ1
    have hz : ‖LaplaceMinorBridge.D Z 0-LaplaceMinorProfile.profile Z 1 0‖ ≤ Ce*Z^(7/8 : ℝ) := by
      simpa using err Z 1 0 0 hZ (by decide) (by decide) (by simpa using hroot) (by positivity)
    have hpow : Z^(7/8 : ℝ) ≤ Z := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num : (7/8 : ℝ) ≤ 1)
    rw [← Real.norm_of_nonneg (LaplaceMajorEndpoints.A_nonneg Z), ← Complex.norm_real,
      ← LaplaceMajorEndpoints.D_zero]
    calc
      _ = ‖(LaplaceMinorBridge.D Z 0-LaplaceMinorProfile.profile Z 1 0)+LaplaceMinorProfile.profile Z 1 0‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖LaplaceMinorBridge.D Z 0-LaplaceMinorProfile.profile Z 1 0‖+‖LaplaceMinorProfile.profile Z 1 0‖ := norm_add_le _ _
      _ ≤ Ce*Z + Z := by
        exact add_le_add (hz.trans (mul_le_mul_of_nonneg_left hpow hCe.le))
          (LaplaceMajorProfileBounds.profile_norm hZ0 (by decide) 0)
      _ = _ := by unfold massC; ring
  intro X q a b hX hq ha hqX hb
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hMassX := hMass X hX
  have hMass2 := hMass (2*X) (by linarith)
  let t := (a : ℝ)/(q : ℝ)+b
  let d (v : ℝ) := LaplaceMinorBridge.D X t-LaplaceMinorBridge.D (X/(1+v)) t
  let p (v : ℝ) := LaplaceMinorProfile.profile X q b-LaplaceMinorProfile.profile (X/(1+v)) q b
  let F (v : ℝ) := d v-p v
  have hMeas : Measurable F := by
    have hd := LaplaceMajorEndpoints.D_measurable t
    have hp : Measurable (fun Y : ℝ => LaplaceMinorProfile.profile Y q b) := by
      unfold LaplaceMinorProfile.profile LaplaceMinorProfile.den
      fun_prop
    have hY : Measurable (fun v : ℝ => X/(1+v)) := by fun_prop
    exact (measurable_const.sub (hd.comp hY)).sub (measurable_const.sub (hp.comp hY))
  have small (v : ℝ) (hv : 0 < v) : ‖F v‖ ≤ A*v*X := by
    have hd := LaplaceMajorEndpoints.lipschitz_difference hX0 hv t
    have hp := LaplaceMajorProfileBounds.profile_difference hX0 hv hq b
    exact (norm_sub_le _ _).trans ((add_le_add (hd.trans (mul_le_mul_of_nonneg_left hMass2 (by positivity))) hp).trans_eq
      (by unfold A; ring))
  have big (v : ℝ) (hv : 0 < v) : ‖F v‖ ≤ B*X := by
    have hY : 0 < X/(1+v) := by positivity
    have hYX : X/(1+v) ≤ X := div_le_self hX0.le (by linarith)
    have hDX := (LaplaceMajorEndpoints.norm_D_le hX0 le_rfl t).trans hMassX
    have hDY := (LaplaceMajorEndpoints.norm_D_le hY hYX t).trans hMassX
    have hPX := LaplaceMajorProfileBounds.profile_norm hX0 hq b
    have hPY := (LaplaceMajorProfileBounds.profile_norm hY hq b).trans hYX
    calc
      _ ≤ ‖d v‖+‖p v‖ := norm_sub_le _ _
      _ ≤ (massC*X+massC*X)+(X+X) := by
        exact add_le_add ((norm_sub_le _ _).trans (add_le_add hDX hDY))
          ((norm_sub_le _ _).trans (add_le_add hPX hPY))
      _ = _ := by unfold B; ring
  have mid (v : ℝ) (hvl : X^(-1/8 : ℝ) ≤ v) (hvr : v ≤ X^(1/8 : ℝ)) : ‖F v‖ ≤ C*X^(7/8 : ℝ) := by
    have hv : 0 < v := (Real.rpow_pos_of_pos hX0 _).trans_le hvl
    by_cases hL : 65536 ≤ X
    · have hY0 : 0 < X/(1+v) := by positivity
      have hYX : X/(1+v) ≤ X := div_le_self hX0.le (by linarith)
      obtain ⟨hY,hqY,hbY⟩ := LaplaceMajorArcRange.range hL hv hvr hq hqX hb
      obtain ⟨hqXX,hbXX⟩ := LaplaceMajorArcRange.center hX1 hq hqX hb
      have hEX := err X q a b hX hq ha hqXX hbXX
      have hEY := err (X/(1+v)) q a b hY hq ha hqY hbY
      have hpow := Real.rpow_le_rpow hY0.le hYX (by norm_num : (0:ℝ)≤7/8)
      have hrewrite : F v = (LaplaceMinorBridge.D X t-LaplaceMinorProfile.profile X q b)-
          (LaplaceMinorBridge.D (X/(1+v)) t-LaplaceMinorProfile.profile (X/(1+v)) q b) := by
        unfold F d p
        ring
      rw [hrewrite]
      calc
        _ ≤ Ce*X^(7/8 : ℝ)+Ce*X^(7/8 : ℝ) :=
          (norm_sub_le _ _).trans (add_le_add hEX (hEY.trans (mul_le_mul_of_nonneg_left hpow hCe.le)))
        _ = 2*Ce*X^(7/8 : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; exact le_add_of_nonneg_right (by positivity)) (by positivity)
    · have hp := Real.rpow_le_rpow hX0.le (le_of_not_ge hL) (by norm_num : (0:ℝ) ≤ 1/8)
      calc
        _ ≤ B*X := big v hv
        _ = (B*X^(1/8 : ℝ))*X^(7/8 : ℝ) := by
          have hpowers : X^(1/8 : ℝ)*X^(7/8 : ℝ) = X := by rw [← Real.rpow_add hX0]; norm_num
          calc
            B*X = B*(X^(1/8 : ℝ)*X^(7/8 : ℝ)) := congrArg (B*·) hpowers.symm
            _ = _ := (mul_assoc _ _ _).symm
        _ ≤ (B*(65536 : ℝ)^(1/8 : ℝ))*X^(7/8 : ℝ) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; exact le_add_of_nonneg_left (by positivity)) (by positivity)
  obtain ⟨hFInt,hFBound⟩ := LaplaceMajorSplit.bound X A B C hX1 hA.le hB.le hC.le F hMeas small big mid
  have hW_eq : W X t = LaplaceMajorDiscrete.W X t := by
    change (∑' n : ℕ, (Real.sqrt ((n : ℝ)/X) : ℂ)*(ArithmeticFunction.vonMangoldt n : ℂ)*
       (Real.exp (-(n : ℝ)/X) : ℂ)*LaplaceMajorDiscrete.e (t*(n : ℝ))) = _
    simp only [LaplaceMajorDiscrete.W, Complex.ofReal_mul]
  have hW : W X t = (∫ v : ℝ in Set.Ioi (0 : ℝ), d v * ((v^(-3/2 : ℝ) : ℝ) : ℂ))/(2*↑(Real.sqrt Real.pi)) :=
    hW_eq.trans (LaplaceMajorDiscrete.discrete hX0 t Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel)
  obtain ⟨hMInt,hM₀⟩ := LaplaceMajorContinuous.profile_eq
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceHalfPowerKernel
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtGammaProfile.2 X hX0 q b
  have hM : M X q b = (∫ v : ℝ in Set.Ioi (0 : ℝ), p v * ((v^(-3/2 : ℝ) : ℝ) : ℂ))/(2*↑(Real.sqrt Real.pi)) := hM₀
  have hPInt : IntegrableOn (fun v : ℝ => p v*((v^(-3/2 : ℝ) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := hMInt
  have hDInt : IntegrableOn (fun v : ℝ => d v*((v^(-3/2 : ℝ) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ)) := by
    convert hFInt.add hPInt using 1
    funext v
    simp only [F, Pi.add_apply]
    ring
  have hInt : (∫ v : ℝ in Set.Ioi (0 : ℝ), F v*((v^(-3/2 : ℝ) : ℝ) : ℂ)) =
      (∫ v : ℝ in Set.Ioi (0 : ℝ), d v*((v^(-3/2 : ℝ) : ℝ) : ℂ))-
      (∫ v : ℝ in Set.Ioi (0 : ℝ), p v*((v^(-3/2 : ℝ) : ℝ) : ℂ)) := by
    simpa only [F, sub_mul] using integral_sub hDInt hPInt
  have hden : (1 : ℝ) ≤ 2*Real.sqrt Real.pi := by
    have hroot : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
    linarith
  change ‖W X t-M X q b‖ ≤ _
  rw [hW,hM, ← sub_div, ← hInt, norm_div]
  have hd : (1 : ℝ) ≤ ‖(2 : ℂ)*↑(Real.sqrt Real.pi)‖ := by
    simpa only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hden
  exact (div_le_self (norm_nonneg _) hd).trans hFBound
