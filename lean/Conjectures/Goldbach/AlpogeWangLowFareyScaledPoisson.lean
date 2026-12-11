import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Instances.ZMultiples

open scoped ContDiff

open MeasureTheory

namespace WangScaledPoissonFourier

noncomputable def modulated (ψ : ℝ → ℂ) (X d α x : ℝ) : ℂ :=
  ψ (d*x/X) * Complex.exp (((2*Real.pi*(d*x*α) : ℝ) : ℂ)*Complex.I)

theorem transform (ψ : ℝ → ℂ) {X d : ℝ} (hX : 0 < X) (hd : 0 < d) (α y : ℝ) :
    FourierTransform.fourier (modulated ψ X d α) y =
      ((X/d : ℝ) : ℂ) * FourierTransform.fourier ψ (X*(y/d-α)) := by
  let s : ℝ := d/X
  let k : ℝ := X*(y/d-α)
  let G : ℝ → ℂ := fun x =>
    Complex.exp (((-2*Real.pi*x*k : ℝ) : ℂ)*Complex.I) • ψ x
  have hPoint (x : ℝ) :
      Complex.exp (((-2*Real.pi*x*y : ℝ) : ℂ)*Complex.I) • modulated ψ X d α x =
      G (s*x) := by
    have ha : d*x/X = s*x := by dsimp [s]; ring
    have hp : ((-2*Real.pi*x*y : ℝ) : ℂ)*Complex.I +
        ((2*Real.pi*(d*x*α) : ℝ) : ℂ)*Complex.I = ((-2*Real.pi*(s*x)*k : ℝ) : ℂ)*Complex.I := by
      rw [← add_mul, ← Complex.ofReal_add]
      congr 2
      dsimp only [s, k]
      field_simp [hX.ne', hd.ne']
      ring
    dsimp only [modulated, G]
    rw [ha, smul_eq_mul, smul_eq_mul, ← hp, Complex.exp_add]
    ring
  have hs : |s⁻¹| = X/d := by
    dsimp only [s]
    rw [inv_div, abs_of_pos (div_pos hX hd)]
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [hPoint]
  rw [Measure.integral_comp_mul_left G s, hs, Complex.real_smul]

end WangScaledPoissonFourier

namespace WangScaledPoissonSummable

theorem int_samples (F : SchwartzMap ℝ ℂ) :
    Summable (fun ell : ℤ => F (ell : ℝ)) := by
  have h := (F.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (by simpa only [Function.comp_def, Real.norm_eq_abs] using h)

end WangScaledPoissonSummable

theorem Conjectures.Goldbach.AlpogeWangLowFareyScaledPoisson : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let FT (ψ : ℝ → ℂ) : ℝ → ℂ := FourierTransform.fourier ψ
    ∀ (ψ : ℝ → ℂ), ContDiff ℝ ⊤ ψ → HasCompactSupport ψ →
      ∀ (X d : ℝ), 0 < X → 0 < d → ∀ α : ℝ,
        Summable (fun ell : ℤ => FT ψ (X * ((ell : ℝ) / d - α))) ∧
        (∑' u : ℤ, ψ (d * (u : ℝ) / X) * e (d * (u : ℝ) * α)) =
          ((X / d : ℝ) : ℂ) * (∑' ell : ℤ, FT ψ (X * ((ell : ℝ) / d - α)))) := by
  classical
  intro e FT ψ hψ hψc X d hX hd α
  let F := WangScaledPoissonFourier.modulated ψ X d α
  have hbase : HasCompactSupport (fun x : ℝ => ψ (d*x/X)) := by
    simpa only [smul_eq_mul, div_mul_eq_mul_div] using hψc.comp_smul (div_ne_zero hd.ne' hX.ne')
  have hc : HasCompactSupport F := hbase.mul_right
  have hs : ContDiff ℝ ∞ F := by
    have hψsmooth : ContDiff ℝ ∞ ψ := hψ.of_le le_top
    have hscale : ContDiff ℝ ∞ (fun x : ℝ => d*x/X) := by fun_prop
    unfold F WangScaledPoissonFourier.modulated
    have harg : ContDiff ℝ ∞ (fun x : ℝ => 2*Real.pi*(d*x*α)) := by fun_prop
    have hcast : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    exact (hψsmooth.comp hscale).mul (((hcast.comp harg).mul contDiff_const).cexp)
  let S : SchwartzMap ℝ ℂ := hc.toSchwartzMap hs
  let K : ℂ := ((X/d : ℝ) : ℂ)
  have hK : K ≠ 0 := by
    change ((X/d : ℝ) : ℂ) ≠ 0
    exact_mod_cast (div_ne_zero hX.ne' hd.ne')
  have hFT (y : ℝ) : FourierTransform.fourier S y = K * FT ψ (X*(y/d-α)) :=
    WangScaledPoissonFourier.transform ψ hX hd α y
  have hsum := WangScaledPoissonSummable.int_samples (FourierTransform.fourier S)
  simp only [hFT] at hsum
  refine ⟨(summable_mul_left_iff hK).mp hsum, ?_⟩
  have hPS := SchwartzMap.tsum_eq_tsum_fourier S 0
  simp only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, hFT, tsum_mul_left] at hPS
  exact hPS
