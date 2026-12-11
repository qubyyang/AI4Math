import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay.Atom
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay.Fourier

namespace ZeroKernelProfile

open AnchoredDecay Complex

noncomputable def g (N p d θ u : ℝ) : ℂ := atom N p 0 θ u - atom N p d θ u
noncomputable def vProfile (N p d θ u : ℝ) : ℂ := v N p 0 θ u - v N p d θ u
noncomputable def aProfile (N p d θ u : ℝ) : ℂ := a N p 0 θ u - a N p d θ u

theorem g_deriv (N p d θ u : ℝ) : HasDerivAt (g N p d θ) (vProfile N p d θ u) u :=
  (atom_deriv N p 0 θ u).sub (atom_deriv N p d θ u)

theorem vProfile_deriv (N p d θ u : ℝ) :
    HasDerivAt (vProfile N p d θ) (aProfile N p d θ u) u :=
  (v_deriv N p 0 θ u).sub (v_deriv N p d θ u)

theorem g_continuous (N p d θ : ℝ) : Continuous (g N p d θ) :=
  continuous_iff_continuousAt.mpr fun u => (g_deriv N p d θ u).continuousAt

theorem vProfile_continuous (N p d θ : ℝ) : Continuous (vProfile N p d θ) :=
  continuous_iff_continuousAt.mpr fun u => (vProfile_deriv N p d θ u).continuousAt

theorem aProfile_continuous (N p d θ : ℝ) : Continuous (aProfile N p d θ) := by
  unfold aProfile a atom fac X
  fun_prop

private theorem g_factor {N : ℝ} (hN : 0 < N) (p d θ u : ℝ) :
    g N p d θ u =
      (((1-Real.exp (-d*u))*(X N u)^p : ℝ) : ℂ)*Complex.exp (c θ*(X N u:ℂ)) := by
  unfold g
  rw [split_atom hN, split_atom hN]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem g_eq {N : ℝ} (hN : 0 < N) (j : ℕ) (η θ u : ℝ) :
    g N ((j : ℝ)+1) (5/2-η) θ u =
      (((1-Real.exp (-(5/2-η)*u))*(Real.exp u/N)^(j+1) : ℝ) : ℂ) *
        Complex.exp (-((84 : ℂ)-2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*((Real.exp u/N:ℝ):ℂ)) := by
  rw [g_factor hN, ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  unfold X c
  congr 2
  ring

theorem g_le {N p d θ u : ℝ} (hN : 0 < N) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    ‖g N p d θ u‖ ≤ E N p u := by
  have hx : 0 < X N u := x_pos hN u
  have h1 : Real.exp (-d*u) ≤ 1 := Real.exp_le_one_iff.mpr (by
    nlinarith only [mul_nonneg hd hu])
  have h0 := Real.exp_nonneg (-d*u)
  have he : 0 ≤ E N p u := by unfold E; positivity
  have hf : g N p d θ u = ((1-Real.exp (-d*u) : ℝ) : ℂ)*atom N p 0 θ u := by
    rw [g_factor hN, split_atom hN]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Complex.ofReal_mul, mul_assoc]
  rw [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1),
    atom_norm hN, neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact mul_le_of_le_one_left he (by linarith)

theorem vProfile_le {N p d θ u : ℝ} (hN : 0 < N) (hp : 0 < p)
    (hd : 0 ≤ d) (hd' : d ≤ 5/2) (ht : |θ| ≤ 1) (hu : 0 ≤ u) :
    ‖vProfile N p d θ u‖ ≤ 2*((p+5/2)*E N p u+91*E N (p+1) u) := by
  unfold vProfile
  exact (norm_sub_le _ _).trans <|
    (add_le_add (first_le hN hp le_rfl (by norm_num) ht hu) (first_le hN hp hd hd' ht hu)).trans_eq
      (by ring)

theorem aProfile_le {N p d θ u : ℝ} (hN : 0 < N) (hp : 0 < p)
    (hd : 0 ≤ d) (hd' : d ≤ 5/2) (ht : |θ| ≤ 1) (hu : 0 ≤ u) :
    ‖aProfile N p d θ u‖ ≤ 2*major N p u := by
  unfold aProfile
  simpa only [two_mul] using (norm_sub_le _ _).trans
    (add_le_add (second_le hN hp le_rfl (by norm_num) ht hu) (second_le hN hp hd hd' ht hu))

theorem g_zero (N p d θ : ℝ) : g N p d θ 0 = 0 := by simp [g, atom]

theorem vProfile_zero_le {N d : ℝ} (hN : 0 < N) (p θ : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 5/2) :
    ‖vProfile N p d θ 0‖ ≤ (5/2)*(1/N)^p*Real.exp (-84/N) := by
  have he : vProfile N p d θ 0 = (d:ℂ)*atom N p 0 θ 0 := by
    unfold vProfile v
    have hAtom : atom N p d θ 0 = atom N p 0 θ 0 := by simp [atom]
    rw [hAtom]
    unfold fac
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd, atom_norm hN]
  have hE : E N p 0 = (1/N)^p*Real.exp (-84/N) := by
    simp only [E, X, Real.exp_zero, mul_one_div, neg_div]
  rw [hE]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [mul_assoc]
  gcongr

end ZeroKernelProfile

open MeasureTheory Set AnchoredDecay

namespace ZeroKernelMoments

noncomputable def M (j : ℕ) : ℝ := (j.factorial : ℝ) / (84 : ℝ) ^ (j + 1)
noncomputable def A (j : ℕ) : ℝ := (j : ℝ) + 1 + 5 / 2
noncomputable def Q (j k : ℕ) : ℝ :=
  (A j) ^ 2 * M (j + k) + (2 * A j + 1) * 91 * M (j + k + 1) + 91 ^ 2 * M (j + k + 2)
noncomputable def simple (N j : ℕ) : ℝ := Real.log (N : ℝ) * M j + M (j + 1)
noncomputable def B (N j : ℕ) : ℝ :=
  (5 / 2 : ℝ) * (1 / (N : ℝ)) ^ (j + 1) * Real.exp (-84 / (N : ℝ)) + 2 * Q j 0
noncomputable def C (N j : ℕ) : ℝ :=
  2 * (Real.log (N : ℝ) * Q j 0 + Q j 1 + 2 * (A j * M j + 91 * M (j + 1)))
noncomputable def first (N p u : ℝ) : ℝ := (p + 5 / 2) * E N p u + 91 * E N (p + 1) u

private theorem N_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < N := by
  exact_mod_cast (show 0 < N by omega)

private theorem log_N_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ Real.log (N : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))

private theorem mass_eq (j : ℕ) : mass ((j : ℝ) + 1) = M j := by
  unfold mass M
  rw [Real.Gamma_nat_eq_factorial,
    show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by simp only [Nat.cast_add, Nat.cast_one],
    Real.rpow_natCast]

private theorem E_nonneg {N : ℝ} (hN : 0 < N) (p u : ℝ) : 0 ≤ E N p u := by
  unfold E
  exact mul_nonneg (Real.rpow_nonneg (x_pos hN u).le _) (Real.exp_nonneg _)

theorem moments (N j : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (E N ((j : ℝ) + 1)) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), E N ((j : ℝ) + 1) u) ≤ M j := by
  simpa only [mass_eq] using AnchoredDecay.moment (N_pos hN) (p := (j : ℝ) + 1) (by positivity)

private theorem weight_by_u (N : ℕ) (hN : 2 ≤ N) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hf₀ : ∀ u, 0 ≤ f u) (hstep : ∀ u, g u = f u * X N u) :
    IntegrableOn (fun u => u * f u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), u * f u) ≤
        Real.log (N : ℝ) * (∫ u in Ioi (0 : ℝ), f u) + (∫ u in Ioi (0 : ℝ), g u) := by
  have hdom : IntegrableOn (fun u => Real.log (N : ℝ) * f u + g u) (Ioi 0) :=
    (hf.const_mul _).add hg
  have hle (u : ℝ) : u * f u ≤ Real.log (N : ℝ) * f u + g u := by
    have h := Real.add_one_le_exp (u - Real.log (N : ℝ))
    rw [Real.exp_sub, Real.exp_log (N_pos hN)] at h
    have hu : u ≤ Real.log (N : ℝ) + X N u := by unfold X; linarith
    rw [hstep u, mul_comm (f u) (X N u), ← add_mul]
    exact mul_le_mul_of_nonneg_right hu (hf₀ u)
  have hi : IntegrableOn (fun u => u * f u) (Ioi 0) := by
    refine hdom.mono' (continuous_id.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg hu.out.le (hf₀ u))]
    exact hle u
  refine ⟨hi, (setIntegral_mono_on hi hdom measurableSet_Ioi (fun u _ => hle u)).trans_eq ?_⟩
  rw [integral_add (hf.const_mul (Real.log (N : ℝ))) hg, integral_const_mul]

theorem weighted_E (N j : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (fun u => u * E N ((j : ℝ) + 1) u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), u * E N ((j : ℝ) + 1) u) ≤ simple N j := by
  have h₀ := moments N j hN
  have h₁ := moments N (j + 1) hN
  simp only [Nat.cast_add, Nat.cast_one] at h₁
  have hi := weight_by_u N hN h₀.1 h₁.1 (E_nonneg (N_pos hN) _)
    (E_step (N_pos hN) ((j : ℝ) + 1))
  exact ⟨hi.1, hi.2.trans (add_le_add (mul_le_mul_of_nonneg_left h₀.2 (log_N_nonneg hN)) h₁.2)⟩

private noncomputable def shifted_major (N p k u : ℝ) : ℝ :=
  (p + 5 / 2) ^ 2 * E N (p + k) u +
    (2 * (p + 5 / 2) + 1) * 91 * E N (p + k + 1) u + 91 ^ 2 * E N (p + k + 1 + 1) u

private theorem shifted_major_int (N j k : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (shifted_major N ((j : ℝ) + 1) k) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), shifted_major N ((j : ℝ) + 1) k u) ≤ Q j k := by
  have c₀ : ((j + k : ℕ) : ℝ) + 1 = (j : ℝ) + 1 + (k : ℝ) := by push_cast; ring
  have c₁ : ((j + k + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 1 + (k : ℝ) + 1 := by push_cast; ring
  have c₂ : ((j + k + 2 : ℕ) : ℝ) + 1 = (j : ℝ) + 1 + (k : ℝ) + 1 + 1 := by push_cast; ring
  have h₀ := moments N (j + k) hN
  have h₁ := moments N (j + k + 1) hN
  have h₂ := moments N (j + k + 2) hN
  rw [c₀] at h₀
  rw [c₁] at h₁
  rw [c₂] at h₂
  let K : ℝ := (2 * A j + 1) * 91
  have hK : 0 ≤ K := by unfold K A; positivity
  have i₀ := h₀.1.const_mul ((A j) ^ 2)
  have i₁ := h₁.1.const_mul K
  have i₂ := h₂.1.const_mul (91 ^ 2 : ℝ)
  have i₀₁ : IntegrableOn (fun u => (A j) ^ 2 * E N ((j : ℝ) + 1 + (k : ℝ)) u +
      K * E N ((j : ℝ) + 1 + (k : ℝ) + 1) u) (Ioi 0) := i₀.add i₁
  refine ⟨i₀₁.add i₂, ?_⟩
  unfold shifted_major
  change (∫ u in Ioi (0 : ℝ), (A j) ^ 2 * E N ((j : ℝ) + 1 + (k : ℝ)) u +
    K * E N ((j : ℝ) + 1 + (k : ℝ) + 1) u + 91 ^ 2 * E N ((j : ℝ) + 1 + (k : ℝ) + 1 + 1) u) ≤ _
  rw [integral_add i₀₁ i₂, integral_add i₀ i₁]
  simp only [integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀.2 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₁.2 hK)) (mul_le_mul_of_nonneg_left h₂.2 (by norm_num))

theorem major_int (N j : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (major N ((j : ℝ) + 1)) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), major N ((j : ℝ) + 1) u) ≤ Q j 0 := by
  have H := shifted_major_int N j 0 hN
  have heq : shifted_major N ((j : ℝ) + 1) ((0 : ℕ) : ℝ) = major N ((j : ℝ) + 1) := by
    funext u
    simp only [shifted_major, AnchoredDecay.major, Nat.cast_zero, add_zero]
  rw [heq] at H
  exact H

theorem weighted_major (N j : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (fun u => u * major N ((j : ℝ) + 1) u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), u * major N ((j : ℝ) + 1) u) ≤ Real.log (N : ℝ) * Q j 0 + Q j 1 := by
  have h₀ := major_int N j hN
  have h₁ := shifted_major_int N j 1 hN
  have hstep (u : ℝ) : shifted_major N ((j : ℝ) + 1) 1 u = major N ((j : ℝ) + 1) u * X N u := by
    unfold shifted_major AnchoredDecay.major
    rw [E_step (N_pos hN) (p := (j : ℝ) + 1 + 1 + 1),
      E_step (N_pos hN) (p := (j : ℝ) + 1 + 1), E_step (N_pos hN) (p := (j : ℝ) + 1)]
    ring
  have hnn (u : ℝ) : 0 ≤ major N ((j : ℝ) + 1) u := by
    unfold AnchoredDecay.major
    positivity [E_nonneg (N_pos hN) ((j : ℝ) + 1) u,
      E_nonneg (N_pos hN) ((j : ℝ) + 1 + 1) u, E_nonneg (N_pos hN) ((j : ℝ) + 1 + 1 + 1) u]
  have H := weight_by_u N hN h₀.1 h₁.1 hnn (by simpa only [Nat.cast_one] using hstep)
  exact ⟨H.1, H.2.trans (add_le_add (mul_le_mul_of_nonneg_left h₀.2 (log_N_nonneg hN)) h₁.2)⟩

theorem first_int (N j : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (first N ((j : ℝ) + 1)) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), first N ((j : ℝ) + 1) u) ≤ A j * M j + 91 * M (j + 1) := by
  have h₀ := moments N j hN
  have h₁ := moments N (j + 1) hN
  simp only [Nat.cast_add, Nat.cast_one] at h₁
  have i₀ := h₀.1.const_mul (A j)
  have i₁ := h₁.1.const_mul (91 : ℝ)
  refine ⟨i₀.add i₁, ?_⟩
  unfold first
  change (∫ u in Ioi (0 : ℝ), A j * E N ((j : ℝ) + 1) u + 91 * E N ((j : ℝ) + 1 + 1) u) ≤ _
  rw [integral_add i₀ i₁, integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀.2 (by unfold A; positivity))
    (mul_le_mul_of_nonneg_left h₁.2 (by norm_num))

theorem weighted_first (N j : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (fun u => u * first N ((j : ℝ) + 1) u) (Ioi 0) := by
  have h₀ := (weighted_E N j hN).1.const_mul (A j)
  have h₁ := (weighted_E N (j + 1) hN).1.const_mul (91 : ℝ)
  simp only [Nat.cast_add, Nat.cast_one] at h₁
  have heq : (fun u => u * first N ((j : ℝ) + 1) u) =
      fun u => A j * (u * E N ((j : ℝ) + 1) u) + 91 * (u * E N ((j : ℝ) + 1 + 1) u) := by
    funext u
    unfold A first
    ring
  rw [heq]
  exact h₀.add h₁

theorem derivative_major (N j : ℕ) (hN : 2 ≤ N) :
    IntegrableOn (fun u => 2 * u * major N ((j : ℝ) + 1) u + 4 * first N ((j : ℝ) + 1) u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), 2 * u * major N ((j : ℝ) + 1) u + 4 * first N ((j : ℝ) + 1) u) ≤ C N j := by
  have hm := weighted_major N j hN
  have hf := first_int N j hN
  simp only [mul_assoc]
  have im := hm.1.const_mul (2 : ℝ)
  have iF := hf.1.const_mul (4 : ℝ)
  refine ⟨im.add iF, ?_⟩
  rw [integral_add im iF, integral_const_mul, integral_const_mul]
  dsimp only [C]
  linarith only [hm.2, hf.2]

end ZeroKernelMoments

namespace ZeroKernelFourierDiff

open Complex Filter MeasureTheory Set
open scoped Topology

private theorem osc_param (u γ : ℝ) :
    HasDerivAt (fun τ => AnchoredDecay.osc τ u)
      (AnchoredDecay.osc γ u * ((u : ℂ)*Complex.I)) γ := by
  have he : (fun τ => AnchoredDecay.osc τ u) = AnchoredDecay.osc u :=
    funext fun τ => by simp only [AnchoredDecay.osc, mul_comm τ u]
  have hv : AnchoredDecay.osc γ u = AnchoredDecay.osc u γ := congrFun he γ
  rw [he, hv]
  exact AnchoredDecay.osc_deriv u γ

theorem continuous_FT {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    Continuous (fun γ => AnchoredDecay.FT γ g) := by
  rw [continuous_iff_continuousAt]
  intro γ
  unfold ContinuousAt AnchoredDecay.FT
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖g u‖) ?_ ?_ hg.norm ?_
  · exact .of_forall fun τ => (AnchoredDecay.osc_int hg τ).aestronglyMeasurable
  · exact .of_forall fun τ => .of_forall fun u =>
      by simp only [norm_mul, AnchoredDecay.osc_norm, mul_one, le_refl]
  · exact .of_forall fun u => (continuousAt_const.mul (osc_param u γ).continuousAt).tendsto

theorem hasDerivAt_FT {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hgu : IntegrableOn (fun u : ℝ => (u : ℂ)*g u) (Ioi (0 : ℝ))) (γ : ℝ) :
    HasDerivAt (fun τ => AnchoredDecay.FT τ g)
      (Complex.I * AnchoredDecay.FT γ (fun u : ℝ => (u : ℂ)*g u)) γ := by
  let F (τ u : ℝ) := g u * AnchoredDecay.osc τ u
  let F' (τ u : ℝ) := Complex.I * (((u : ℂ)*g u) * AnchoredDecay.osc τ u)
  have hdiff (τ u : ℝ) : HasDerivAt (fun z => F z u) (F' τ u) τ := by
    convert (osc_param u τ).const_mul (g u) using 1
    dsimp only [F']
    ring
  have hbound (τ u : ℝ) : ‖F' τ u‖ = ‖(u : ℂ)*g u‖ := by
    simp only [F', norm_mul, Complex.norm_I, AnchoredDecay.osc_norm, mul_one, one_mul]
  have hm : Integrable (F' γ) (volume.restrict (Ioi (0 : ℝ))) :=
    (AnchoredDecay.osc_int hgu γ).const_mul Complex.I
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := (univ : Set ℝ)) (x₀ := γ)
    (F := F) (F' := F') (bound := fun u : ℝ => ‖(u : ℂ)*g u‖)
    univ_mem
    (.of_forall fun τ => (AnchoredDecay.osc_int hg τ).aestronglyMeasurable)
    (AnchoredDecay.osc_int hg γ) hm.aestronglyMeasurable
    (.of_forall fun u τ _ => (hbound τ u).le) hgu.norm
    (.of_forall fun u τ _ => hdiff τ u)
  simpa only [AnchoredDecay.FT, F, F', integral_const_mul] using hD.2

theorem deriv_FT {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hgu : IntegrableOn (fun u : ℝ => (u : ℂ)*g u) (Ioi (0 : ℝ))) (γ : ℝ) :
    deriv (fun τ => AnchoredDecay.FT τ g) γ =
      Complex.I * AnchoredDecay.FT γ (fun u : ℝ => (u : ℂ)*g u) :=
  (hasDerivAt_FT hg hgu γ).deriv

theorem contDiff_FT {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0 : ℝ)))
    (hgu : IntegrableOn (fun u : ℝ => (u : ℂ)*g u) (Ioi (0 : ℝ))) :
    ContDiff ℝ 1 (fun γ => AnchoredDecay.FT γ g) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun γ => (hasDerivAt_FT hg hgu γ).differentiableAt, ?_⟩
  rw [show deriv (fun γ => AnchoredDecay.FT γ g) =
    fun γ => Complex.I * AnchoredDecay.FT γ (fun u : ℝ => (u : ℂ)*g u) from
      funext (deriv_FT hg hgu)]
  exact continuous_const.mul (continuous_FT hgu)

end ZeroKernelFourierDiff

namespace ZeroKernelAssembly

open Complex Set Filter MeasureTheory

noncomputable section

def weighted (g : ℝ → ℂ) (u : ℝ) : ℂ := (u : ℂ) * g u
def firstWeighted (g v : ℝ → ℂ) (u : ℝ) : ℂ := weighted v u + g u
def secondWeighted (v a : ℝ → ℂ) (u : ℝ) : ℂ := weighted a u + 2 * v u

theorem weighted_d {g v : ℝ → ℂ} (hd : ∀ u, HasDerivAt g (v u) u) (u : ℝ) :
    HasDerivAt (weighted g) (firstWeighted g v u) u := by
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) u := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id u).ofReal_comp
  exact (hid.mul (hd u)).congr_deriv (by
    simp only [firstWeighted, weighted]
    ring)

theorem firstWeighted_d {g v a : ℝ → ℂ} (hd : ∀ u, HasDerivAt g (v u) u)
    (hd' : ∀ u, HasDerivAt v (a u) u) (u : ℝ) :
    HasDerivAt (firstWeighted g v) (secondWeighted v a u) u := by
  exact ((weighted_d hd' u).add (hd u)).congr_deriv (by
    unfold firstWeighted secondWeighted weighted
    ring)

theorem dominated {f : ℝ → ℂ} {A : ℝ → ℝ} (hf : Continuous f)
    (hA : IntegrableOn A (Ioi (0:ℝ))) (hb : ∀ u ≥ 0, ‖f u‖ ≤ A u) :
    IntegrableOn f (Ioi (0:ℝ)) := by
  apply hA.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  exact hb u hu.out.le

theorem norm_weighted {f : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) :
    ‖weighted f u‖ = u * ‖f u‖ := by
  rw [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]

theorem integral_bound {f : ℝ → ℂ} {A : ℝ → ℝ} (hA : IntegrableOn A (Ioi (0:ℝ)))
    (hb : ∀ u ≥ 0, ‖f u‖ ≤ A u) : (∫ u in Ioi (0:ℝ), ‖f u‖) ≤ ∫ u in Ioi (0:ℝ), A u := by
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hA ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with u hu
  exact hb u hu.out.le

private theorem norm_FT (g : ℝ → ℂ) (γ : ℝ) :
    ‖AnchoredDecay.FT γ g‖ ≤ ∫ u in Ioi (0:ℝ), ‖g u‖ := by
  unfold AnchoredDecay.FT
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, AnchoredDecay.osc_norm, mul_one]

theorem estimates {g v a : ℝ → ℂ} (hd : ∀ u, HasDerivAt g (v u) u)
    (hd' : ∀ u, HasDerivAt v (a u) u) (hg0 : g 0 = 0)
    (hg : IntegrableOn g (Ioi (0:ℝ))) (hv : IntegrableOn v (Ioi (0:ℝ)))
    (ha : IntegrableOn a (Ioi (0:ℝ)))
    (hG : IntegrableOn (weighted g) (Ioi (0:ℝ)))
    (hV : IntegrableOn (firstWeighted g v) (Ioi (0:ℝ)))
    (hA : IntegrableOn (secondWeighted v a) (Ioi (0:ℝ)))
    {M B L C : ℝ}
    (hm : (∫ u in Ioi (0:ℝ), ‖g u‖) ≤ M)
    (hb : ‖v 0‖ + (∫ u in Ioi (0:ℝ), ‖a u‖) ≤ B)
    (hL : (∫ u in Ioi (0:ℝ), ‖weighted g u‖) ≤ L)
    (hc : (∫ u in Ioi (0:ℝ), ‖secondWeighted v a u‖) ≤ C) :
    ContDiff ℝ 1 (fun γ => AnchoredDecay.FT γ g) ∧ ∀ γ,
      ‖AnchoredDecay.FT γ g‖ ≤ (if γ = 0 then M else min M (B / γ^2)) ∧
      ‖deriv (fun γ => AnchoredDecay.FT γ g) γ‖ ≤
        (if γ = 0 then L else min L (C / γ^2)) := by
  have hG' : IntegrableOn (fun u : ℝ => (u:ℂ)*g u) (Ioi (0:ℝ)) := hG
  refine ⟨ZeroKernelFourierDiff.contDiff_FT hg hG', ?_⟩
  intro γ
  rw [ZeroKernelFourierDiff.deriv_FT hg hG' γ, norm_mul, Complex.norm_I, one_mul]
  have hF := (norm_FT g γ).trans hm
  have hW := (norm_FT (weighted g) γ).trans hL
  by_cases hγ : γ = 0
  · simp only [ite_eq_left hγ]
    change ‖AnchoredDecay.FT γ g‖ ≤ M ∧ ‖AnchoredDecay.FT γ (weighted g)‖ ≤ L
    exact ⟨hF, hW⟩
  · simp only [ite_eq_right hγ]
    refine ⟨le_min hF ?_, le_min hW ?_⟩
    · exact (AnchoredDecay.twice hd hd' hg hv ha hg0 hγ).trans
        (div_le_div_of_nonneg_right hb (sq_nonneg _))
    · have h0 : weighted g 0 = 0 := by simp [weighted]
      have hv0 : firstWeighted g v 0 = 0 := by simp [firstWeighted, weighted, hg0]
      have hIBP := AnchoredDecay.twice (weighted_d hd) (firstWeighted_d hd hd') hG hV hA h0 hγ
      rw [hv0, norm_zero, zero_add] at hIBP
      exact hIBP.trans (div_le_div_of_nonneg_right hc (sq_nonneg _))

end
end ZeroKernelAssembly

open Set MeasureTheory

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative : (by
  classical
  exact
    let M := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun j k : ℕ =>
      (A j)^2*M (j+k)+(2*A j+1)*91*M (j+k+1)+91^2*M (j+k+2)
    let simple := fun (N j : ℕ) => Real.log (N : ℝ)*M j+M (j+1)
    let B := fun (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q j 0
    let C := fun (N j : ℕ) =>
      2*(Real.log (N : ℝ)*Q j 0+Q j 1+2*(A j*M j+91*M (j+1)))
    let H := fun (N j : ℕ) (η θ γ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        (((1-Real.exp (-(5/2-η)*u))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let cap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then M j else min (M j) (B N j/γ^2)
    let rateCap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then simple N j else min (simple N j) (C N j/γ^2)
    ∀ (N j : ℕ) (η θ : ℝ), 2 ≤ N → 0 < η → η ≤ 1/16 → |θ| ≤ 1 →
      ContDiff ℝ 1 (H N j η θ) ∧
      ∀ γ : ℝ, ‖H N j η θ γ‖ ≤ cap N j γ ∧
        ‖deriv (H N j η θ) γ‖ ≤ rateCap N j γ) := by
  classical
  intro M A Q simple B C H cap rateCap N j η θ hN hη hη' hθ
  let n : ℝ := N
  let p : ℝ := (j : ℝ)+1
  let d : ℝ := 5/2 - η
  let g := ZeroKernelProfile.g n p d θ
  let v := ZeroKernelProfile.vProfile n p d θ
  let a := ZeroKernelProfile.aProfile n p d θ
  let e := AnchoredDecay.E n p
  let e₁ := ZeroKernelMoments.first n p
  let e₂ := AnchoredDecay.major n p
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < N by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd' : d ≤ 5/2 := by dsimp [d]; linarith
  have h0 : g 0 = 0 := ZeroKernelProfile.g_zero n p d θ
  have hbound (u : ℝ) (hu : 0 ≤ u) : ‖g u‖ ≤ e u :=
    ZeroKernelProfile.g_le hn hd hu
  have hboundV (u : ℝ) (hu : 0 ≤ u) : ‖v u‖ ≤ 2*e₁ u :=
    ZeroKernelProfile.vProfile_le hn hp hd hd' hθ hu
  have hboundA (u : ℝ) (hu : 0 ≤ u) : ‖a u‖ ≤ 2*e₂ u :=
    ZeroKernelProfile.aProfile_le hn hp hd hd' hθ hu
  have eData := ZeroKernelMoments.moments N j hN
  have eWeighted := ZeroKernelMoments.weighted_E N j hN
  have majorData := ZeroKernelMoments.major_int N j hN
  have firstWeightedData := ZeroKernelMoments.weighted_first N j hN
  have secondWeightedData := ZeroKernelMoments.derivative_major N j hN
  have e₁I : IntegrableOn e₁ (Ioi (0:ℝ)) :=
    (eData.1.const_mul (p+5/2)).add
      ((AnchoredDecay.moment hn (show 0 < p+1 by linarith)).1.const_mul 91)
  have gC : Continuous g := ZeroKernelProfile.g_continuous n p d θ
  have vC : Continuous v := ZeroKernelProfile.vProfile_continuous n p d θ
  have aC : Continuous a := ZeroKernelProfile.aProfile_continuous n p d θ
  have hg : IntegrableOn g (Ioi (0:ℝ)) := ZeroKernelAssembly.dominated gC eData.1 hbound
  have hv : IntegrableOn v (Ioi (0:ℝ)) := ZeroKernelAssembly.dominated vC (e₁I.const_mul 2) hboundV
  have ha : IntegrableOn a (Ioi (0:ℝ)) :=
    ZeroKernelAssembly.dominated aC (majorData.1.const_mul 2) hboundA
  have weightedC (f : ℝ → ℂ) (hf : Continuous f) : Continuous (ZeroKernelAssembly.weighted f) := by
    unfold ZeroKernelAssembly.weighted
    fun_prop
  have H0 (u : ℝ) (hu : 0 ≤ u) : ‖ZeroKernelAssembly.weighted g u‖ ≤ u*e u := by
    rw [ZeroKernelAssembly.norm_weighted hu]
    exact mul_le_mul_of_nonneg_left (hbound u hu) hu
  have H1 (u : ℝ) (hu : 0 ≤ u) :
      ‖ZeroKernelAssembly.firstWeighted g v u‖ ≤ 2*(u*e₁ u)+e u := by
    unfold ZeroKernelAssembly.firstWeighted
    refine (norm_add_le _ _).trans ?_
    rw [ZeroKernelAssembly.norm_weighted hu]
    nlinarith only [mul_le_mul_of_nonneg_left (hboundV u hu) hu, hbound u hu]
  have H2 (u : ℝ) (hu : 0 ≤ u) :
      ‖ZeroKernelAssembly.secondWeighted v a u‖ ≤ 2*u*e₂ u+4*e₁ u := by
    unfold ZeroKernelAssembly.secondWeighted
    refine (norm_add_le _ _).trans ?_
    rw [ZeroKernelAssembly.norm_weighted hu, norm_mul]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left (hboundA u hu) hu, hboundV u hu]
  have hG := ZeroKernelAssembly.dominated (weightedC _ gC) eWeighted.1 H0
  have hV : IntegrableOn (ZeroKernelAssembly.firstWeighted g v) (Ioi (0:ℝ)) :=
    ZeroKernelAssembly.dominated ((weightedC _ vC).add gC)
      ((firstWeightedData.const_mul 2).add eData.1) H1
  have hA : IntegrableOn (ZeroKernelAssembly.secondWeighted v a) (Ioi (0:ℝ)) :=
    ZeroKernelAssembly.dominated ((weightedC _ aC).add (continuous_const.mul vC))
      secondWeightedData.1 H2
  have hmass : (∫ u in Ioi (0:ℝ), ‖g u‖) ≤ M j :=
    (ZeroKernelAssembly.integral_bound eData.1 hbound).trans eData.2
  have hsimple : (∫ u in Ioi (0:ℝ), ‖ZeroKernelAssembly.weighted g u‖) ≤ simple N j :=
    (ZeroKernelAssembly.integral_bound eWeighted.1 H0).trans eWeighted.2
  have hsecond : (∫ u in Ioi (0:ℝ), ‖ZeroKernelAssembly.secondWeighted v a u‖) ≤ C N j :=
    (ZeroKernelAssembly.integral_bound secondWeightedData.1 H2).trans secondWeightedData.2
  have hn0 : ‖v 0‖ ≤ (5/2 : ℝ)*(1/n)^p*Real.exp (-84/n) :=
    ZeroKernelProfile.vProfile_zero_le hn p θ hd hd'
  have hpcast : p = ((j+1 : ℕ) : ℝ) := by simp [p]
  rw [hpcast, Real.rpow_natCast] at hn0
  have hmajor0 : (∫ u in Ioi (0:ℝ), ‖a u‖) ≤ 2*Q j 0 := by
    refine (ZeroKernelAssembly.integral_bound (majorData.1.const_mul 2) hboundA).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left majorData.2 (by norm_num)
  have hfirst : ‖v 0‖ + (∫ u in Ioi (0:ℝ), ‖a u‖) ≤ B N j := by
    exact add_le_add hn0 hmajor0
  have hH : H N j η θ = fun γ => AnchoredDecay.FT γ g := by
    funext γ
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    change _ * AnchoredDecay.osc γ u = g u * AnchoredDecay.osc γ u
    rw [show g u = _ from ZeroKernelProfile.g_eq hn j η θ u]
  rw [hH]
  exact ZeroKernelAssembly.estimates (ZeroKernelProfile.g_deriv n p d θ)
    (ZeroKernelProfile.vProfile_deriv n p d θ) h0 hg hv ha hG hV hA hmass hfirst hsimple hsecond
