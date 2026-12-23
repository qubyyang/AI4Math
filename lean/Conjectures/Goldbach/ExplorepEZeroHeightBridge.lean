import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

private lemma intervalIntegrable_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum' s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [hsum, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_ite_le_eq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {f : ℝ → E} (hf : Continuous f) :
    IntervalIntegrable (fun t => if a ≤ t then f t else 0) MeasureTheory.volume 0 1 ∧
    (∫ t in (0:ℝ)..1, if a ≤ t then f t else 0) = ∫ t in a..1, f t := by
  have h_left_ae :
      (fun t => if a ≤ t then f t else 0) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 a)]
        (fun _ => (0 : E)) := by
    rw [Set.uIoc_of_le ha0]
    have hmem : ∀ᵐ t ∂MeasureTheory.volume, t ≠ a := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [MeasureTheory.ae_restrict_of_ae hmem, MeasureTheory.ae_restrict_mem measurableSet_Ioc]
      with t hne ht
    have hlt : ¬ a ≤ t := not_le.mpr (lt_of_le_of_ne ht.2 hne)
    simp [hlt]
  have h_left_int :
      IntervalIntegrable (fun t => if a ≤ t then f t else 0) MeasureTheory.volume 0 a :=
    (intervalIntegrable_const (c := (0 : E))).congr_ae h_left_ae.symm
  have h_left_eq : (∫ t in (0:ℝ)..a, if a ≤ t then f t else 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae_restrict h_left_ae, intervalIntegral.integral_zero]
  have h_right_eqOn :
      Set.EqOn (fun t => if a ≤ t then f t else 0) f (Set.uIoc a 1) := by
    rw [Set.uIoc_of_le ha1]
    intro t ht
    simp [le_of_lt ht.1]
  have h_right_int :
      IntervalIntegrable (fun t => if a ≤ t then f t else 0) MeasureTheory.volume a 1 :=
    (hf.intervalIntegrable a 1).congr h_right_eqOn.symm
  have h_right_eq : (∫ t in a..1, if a ≤ t then f t else 0) = ∫ t in a..1, f t :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards with t ht
      exact h_right_eqOn ht)
  refine ⟨h_left_int.trans h_right_int, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h_left_int h_right_int,
      h_left_eq, zero_add, h_right_eq]

private lemma intervalIntegrable_ite_le_const {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (c : ℝ) :
    IntervalIntegrable (fun t => if a ≤ t then c else 0) MeasureTheory.volume 0 1 :=
  (integral_ite_le_eq_sub ha0 ha1 (f := fun _ => c) continuous_const).1

private lemma hasDerivAt_cexp_mul_I (u t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((u * s : ℝ) : ℂ) * Complex.I))
      (((u : ℂ) * Complex.I) * Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => ((u : ℂ) * Complex.I) * (s : ℂ))
      (((u : ℂ) * Complex.I) * (1 : ℂ)) t :=
    h1.const_mul ((u : ℂ) * Complex.I)
  have h3 : HasDerivAt (fun s : ℝ => Complex.exp (((u : ℂ) * Complex.I) * (s : ℂ)))
      (Complex.exp (((u : ℂ) * Complex.I) * (t : ℂ)) * (((u : ℂ) * Complex.I) * (1 : ℂ))) t :=
    h2.cexp
  have harg : ∀ s : ℝ, ((u : ℂ) * Complex.I) * (s : ℂ) = ((u * s : ℝ) : ℂ) * Complex.I := by
    intro s; push_cast; ring
  convert h3 using 1
  · ext s; rw [harg s]
  · rw [harg t]; ring

theorem Conjectures.Goldbach.ExplorepEZeroHeightBridge : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let g := fun χ : DirichletCharacter ℂ N => sInf (insert (1:ℝ) {t : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0 ∧ t = |s.im| * Real.log (N:ℝ)})
    let L := fun t : ℝ => O.filter (fun χ => g χ ≤ t)
    let C := fun t : ℝ => ∑ χ ∈ L t, X χ
    let F := fun u : ℝ => ∑ χ ∈ O, (X χ : ℂ) * Complex.exp (((u*g χ : ℝ):ℂ) * Complex.I)
    ∀ u : ℝ, ‖F u - (M:ℂ) * Complex.exp ((u:ℂ)*Complex.I)‖^2 ≤
      u^2 * ∫ t in (0:ℝ)..1, (C t)^2) := by
  classical
  intro N _hN hN8 _hEven O I w v A B X M g L C F u
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ N)
  have hg_bounds : ∀ χ : DirichletCharacter ℂ N, 0 ≤ g χ ∧ g χ ≤ 1 := by
    intro χ
    set S : Set ℝ := insert (1 : ℝ) {t : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧
      DirichletCharacter.LFunction χ s = 0 ∧ t = |s.im| * Real.log (N : ℝ)}
    have hS_ne : S.Nonempty := Set.insert_nonempty _ _
    have hS_lb : ∀ t ∈ S, 0 ≤ t := by
      intro t ht
      rcases ht with rfl | ⟨s, _, _, _, rfl⟩
      · norm_num
      · exact mul_nonneg (abs_nonneg s.im) hlogN_nonneg
    have hS_bdd : BddBelow S := ⟨0, hS_lb⟩
    exact ⟨le_csInf hS_ne hS_lb, csInf_le hS_bdd (Set.mem_insert _ _)⟩
  have hC_eq : ∀ t : ℝ, C t = ∑ χ ∈ O, if g χ ≤ t then X χ else 0 := by
    intro t
    simp only [C, L, Finset.sum_filter]
  have hC_int : IntervalIntegrable C MeasureTheory.volume 0 1 := by
    have hfun : C = fun t => ∑ χ ∈ O, if g χ ≤ t then X χ else 0 := funext hC_eq
    rw [hfun]
    exact intervalIntegrable_finset_sum' O fun χ _ =>
      intervalIntegrable_ite_le_const (hg_bounds χ).1 (hg_bounds χ).2 (X χ)
  have hC_abs_int : IntervalIntegrable (fun t => |C t|) MeasureTheory.volume 0 1 := by
    simpa [Real.norm_eq_abs] using hC_int.norm
  have hC_sq_eq : ∀ t : ℝ, (C t)^2 = ∑ χ ∈ O, ∑ ψ ∈ O,
      if max (g χ) (g ψ) ≤ t then X χ * X ψ else 0 := by
    intro t
    rw [sq, hC_eq t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    by_cases h1 : g χ ≤ t <;> by_cases h2 : g ψ ≤ t <;> simp [h1, h2, max_le_iff]
  have hC_sq_int : IntervalIntegrable (fun t => (C t)^2) MeasureTheory.volume 0 1 := by
    have hfun : (fun t => (C t)^2) = fun t => ∑ χ ∈ O, ∑ ψ ∈ O,
        if max (g χ) (g ψ) ≤ t then X χ * X ψ else 0 := funext hC_sq_eq
    rw [hfun]
    refine intervalIntegrable_finset_sum' O fun χ _ => intervalIntegrable_finset_sum' O fun ψ _ => ?_
    exact intervalIntegrable_ite_le_const
      (le_trans (hg_bounds χ).1 (le_max_left _ _))
      (max_le (hg_bounds χ).2 (hg_bounds ψ).2)
      (X χ * X ψ)
  let phi : ℝ → ℂ := fun t => Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)
  let dphi : ℝ → ℂ := fun t => ((u : ℂ) * Complex.I) * phi t
  have hdphi_cont : Continuous dphi := by
    dsimp [dphi, phi]
    fun_prop
  have hftc : ∀ χ : DirichletCharacter ℂ N,
      (∫ t in (0:ℝ)..1, if g χ ≤ t then (X χ : ℂ) * dphi t else 0) =
        (X χ : ℂ) * (phi 1 - phi (g χ)) := by
    intro χ
    have hcont : Continuous (fun t => (X χ : ℂ) * dphi t) := continuous_const.mul hdphi_cont
    rw [(integral_ite_le_eq_sub (hg_bounds χ).1 (hg_bounds χ).2 hcont).2]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_cexp_mul_I u t) (hdphi_cont.intervalIntegrable (g χ) 1)
  have hterm_int : ∀ χ ∈ O,
      IntervalIntegrable (fun t => if g χ ≤ t then (X χ : ℂ) * dphi t else 0)
        MeasureTheory.volume 0 1 := fun χ _ =>
    (integral_ite_le_eq_sub (hg_bounds χ).1 (hg_bounds χ).2
      (continuous_const.mul hdphi_cont)).1
  have hsum_eq :
      F u - (M : ℂ) * Complex.exp ((u : ℂ) * Complex.I) =
        -(∫ t in (0:ℝ)..1, (C t : ℂ) * dphi t) := by
    have hpoint : ∀ t : ℝ,
        (C t : ℂ) * dphi t = ∑ χ ∈ O, if g χ ≤ t then (X χ : ℂ) * dphi t else 0 := by
      intro t
      rw [hC_eq t, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      split_ifs <;> simp
    simp_rw [hpoint]
    rw [intervalIntegral_finset_sum' O hterm_int]
    simp_rw [hftc]
    have hphi1 : phi 1 = Complex.exp ((u : ℂ) * Complex.I) := by simp [phi]
    have hphi_g : ∀ χ, phi (g χ) = Complex.exp (((u * g χ : ℝ) : ℂ) * Complex.I) := fun _ => rfl
    simp_rw [hphi1, hphi_g]
    simp only [F, M, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hnorm_dphi : ∀ t : ℝ, ‖dphi t‖ = |u| := by
    intro t
    simp only [dphi, phi, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_le : ‖F u - (M : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ ≤
      |u| * ∫ t in (0:ℝ)..1, |C t| := by
    rw [hsum_eq, norm_neg]
    calc
      ‖∫ t in (0:ℝ)..1, (C t : ℂ) * dphi t‖
        ≤ ∫ t in (0:ℝ)..1, ‖(C t : ℂ) * dphi t‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ t in (0:ℝ)..1, |u| * |C t| := by
            refine intervalIntegral.integral_congr fun t _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_dphi t, mul_comm]
      _ = |u| * ∫ t in (0:ℝ)..1, |C t| :=
            intervalIntegral.integral_const_mul _ _
  have hcs : (∫ t in (0:ℝ)..1, |C t|)^2 ≤ ∫ t in (0:ℝ)..1, (C t)^2 := by
    set c : ℝ := ∫ t in (0:ℝ)..1, |C t|
    have hexpand : ∀ t : ℝ, (|C t| - c)^2 = (C t)^2 - (2 * c) * |C t| + c^2 := by
      intro t
      have hsq : |C t|^2 = (C t)^2 := sq_abs (C t)
      nlinarith
    have hnn : 0 ≤ ∫ t in (0:ℝ)..1, (|C t| - c)^2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    have hint1 : IntervalIntegrable (fun t => (C t)^2 - (2 * c) * |C t|)
        MeasureTheory.volume 0 1 :=
      hC_sq_int.sub (hC_abs_int.const_mul (2 * c))
    have heq : (∫ t in (0:ℝ)..1, (|C t| - c)^2) =
        (∫ t in (0:ℝ)..1, (C t)^2) - c^2 := by
      simp_rw [hexpand]
      rw [intervalIntegral.integral_add hint1 (intervalIntegrable_const),
          intervalIntegral.integral_sub hC_sq_int (hC_abs_int.const_mul (2 * c)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, one_smul]
      change (∫ t in (0:ℝ)..1, (C t)^2) - (2 * c) * c + c^2 = _
      ring
    linarith
  have hnorm_nonneg : 0 ≤ ‖F u - (M : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖ := norm_nonneg _
  have hrhs_nonneg : 0 ≤ |u| * ∫ t in (0:ℝ)..1, |C t| :=
    mul_nonneg (abs_nonneg u) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _)
  calc
    ‖F u - (M : ℂ) * Complex.exp ((u : ℂ) * Complex.I)‖^2
      ≤ (|u| * ∫ t in (0:ℝ)..1, |C t|)^2 := by nlinarith
    _ = u^2 * (∫ t in (0:ℝ)..1, |C t|)^2 := by
          rw [mul_pow, sq_abs]
    _ ≤ u^2 * ∫ t in (0:ℝ)..1, (C t)^2 :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg u)
