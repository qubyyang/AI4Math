import Mathlib

open MeasureTheory Filter FormalMultilinearSeries
open scoped Topology

theorem Conjectures.EdgePublic.HcLaurentRegularizationAndConstantTerm : (by
  classical
  exact (∀ (X G:Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      [Group G] (μ:MeasureTheory.Measure X) (Ω:Set X) (v:X → ℤ)
      (k:ℕ) (θ:Fin k → X → ℂ)
      (V:Submodule ℂ (LocallyConstant X ℂ)) (act:G → V ≃ₗ[ℂ] V)
      (Z:ℤ → V →ₗ[ℂ] ℂ) (s:Finset ℕ) (q:ℕ → ℂ) (m:ℕ) (H:ℂ → ℂ),
      let a:=fun (f:V) x => f.val x*∏ i,θ i x
      let S:=fun n => Ω ∩ {x | v x=n}
      let Q:=fun z:ℂ => ∑ j∈s,q j*z^j
      let P:=fun n:ℤ => ∑ j∈s,q j • Z (n-j)
      let num:=fun (f:V) (z:ℂ) => ∑' n:ℤ, P n f*z^n
      IsOpen Ω → ContinuousOn v Ω →
      (∀ f, f∈V ↔ HasCompactSupport (f:X → ℂ)) →
      (∀ n f, MeasureTheory.IntegrableOn (a f) (S n) μ ∧
        Z n f=∫ x in S n, a f x ∂μ) →
      (∀ n g f, Z n (act g f)=Z n f) →
      (∀ f:V, ∃ l:ℤ, ∀ n<l, ∀ x∈S n, f.val x=0) →
      (∀ f, (Function.support (fun n => P n f)).Finite) →
      AnalyticAt ℂ H 1 → H 1≠0 → (∀ z:ℂ, Q z=(z-1)^m*H z) →
      (k=0 → ∀ f:V, (Function.support (fun n:ℤ =>
        ∑ j∈s, q j*(∫ x in S (n-j), f.val x ∂μ))).Finite) ∧
      (k=1 → ∀ (i:Fin k) (f:V), (Function.support (fun n:ℤ =>
        ∑ j∈s, q j*(∫ x in S (n-j), f.val x*θ i x ∂μ))).Finite) ∧
      ∃ C:ℕ → V →ₗ[ℂ] ℂ,
        (∀ f, ∃ r:ℝ, 0<r ∧ ∀ z:ℂ, ‖z-1‖<r →
          HasSum (fun j:ℕ => C j f*(z-1)^j) (num f z/H z)) ∧
        (∀ j g f, C j (act g f)=C j f) ∧
        (∀ (E:Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
          [FiniteDimensional ℂ E] (ι:E →ₗ[ℂ] V) j, Continuous ((C j).comp ι)) ∧
        (∀ f:V, tsupport (f.val:X → ℂ)⊆Ω →
          (v '' tsupport (f.val:X → ℂ)).Finite ∧
          (∀ j< m, C j f=0) ∧ C m f=∫ x in Ω, a f x ∂μ) ∧
        ∀ f, MeasureTheory.IntegrableOn (a f) Ω μ →
          (∀ j< m, C j f=0) ∧ C m f=(∫ x in Ω, a f x ∂μ) ∧
          Filter.Tendsto (fun t:ℝ => ∑' n:ℤ, (t:ℂ)^n*Z n f)
            (nhdsWithin 1 (Set.Iio 1)) (nhds (C m f)))) := by
  classical
  intro X G _ _ _ _ μ Ω v k θ V act Z s q m H a S Q P num ho hv hc hz hi hl hf hH hn hQ
  have pe (n : ℤ) (f : V) : P n f = ∑ j ∈ s, q j * Z (n-j) f := by
    simp [P, LinearMap.sum_apply]
  have finite (f : V) : (Function.support (fun n : ℤ =>
      ∑ j ∈ s, q j * ∫ x in S (n-j), a f x ∂μ)).Finite := by
    simpa only [pe, fun n => (hz n f).2] using hf f
  refine ⟨?_, ?_, ?_⟩
  · intro hk f
    simpa [a, show ∀ x, (∏ i, θ i x) = 1 from by
      intro x
      haveI : IsEmpty (Fin k) := by rw [hk]; infer_instance
      simp] using finite f
  · intro hk i f
    letI : Unique (Fin k) := hk.symm ▸ (inferInstance : Unique (Fin 1))
    simpa [a, Fintype.prod_unique, Subsingleton.elim (default : Fin k) i] using finite f
  let F := fun f : V => fun z : ℂ => num f z / H z
  have sm (f : V) (z : ℂ) : Summable (fun n : ℤ => P n f * z^n) :=
    summable_of_ne_finset_zero (s := (hf f).toFinset) fun n h => by
      simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
      simp [h]
  have an (f : V) : AnalyticAt ℂ (F f) 1 := by
    change AnalyticAt ℂ (fun z => num f z / H z) 1
    refine AnalyticAt.div (f := num f) ?_ hH hn
    have e : num f = fun z => ∑ n ∈ (hf f).toFinset, P n f * z^n := by
      funext z
      apply tsum_eq_sum
      intro n h
      simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
      simp [h]
    rw [e]
    exact Finset.analyticAt_fun_sum _ fun n _ =>
      analyticAt_const.mul (analyticAt_id.zpow one_ne_zero)
  unfold AnalyticAt at an
  choose p hp using an
  let C : ℕ → V →ₗ[ℂ] ℂ := fun j =>
    { toFun := fun f => (p f).coeff j
      map_add' := by
        intro f g
        have e : F (f+g) = F f + F g := by
          funext z
          simp only [F, num, map_add, add_mul, (sm f z).tsum_add (sm g z), add_div, Pi.add_apply]
        have h := hp (f+g)
        rw [e] at h
        rw [h.eq_formalMultilinearSeries ((hp f).add (hp g))]
        rfl
      map_smul' := by
        intro c f
        have e : F (c • f) = c • F f := by
          funext z
          simp only [F, num, map_smul, smul_eq_mul, mul_assoc, tsum_mul_left,
            Pi.smul_apply, mul_div_assoc]
        have h := hp (c • f)
        rw [e] at h
        rw [h.eq_formalMultilinearSeries ((hp f).const_smul (c := c))]
        rfl }
  refine ⟨C, ?_, ?_, fun _ _ _ _ ι j => ((C j).comp ι).continuous_of_finiteDimensional, ?_⟩
  · intro f
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (hasFPowerSeriesAt_iff'.mp (hp f))
    refine ⟨r, hr, fun z hz' => ?_⟩
    simpa only [C, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_comm] using
      h (y := z) (by rwa [dist_eq_norm])
  · intro j g f
    have e : F (act g f) = F f := by
      funext z
      simp only [F, num, pe, hi]
    have h := hp (act g f)
    rw [e] at h
    change (p (act g f)).coeff j = (p f).coeff j
    rw [h.eq_formalMultilinearSeries (hp f)]
  suffices main : ∀ f, IntegrableOn (a f) Ω μ →
      (∀ j < m, C j f = 0) ∧ C m f = (∫ x in Ω, a f x ∂μ) ∧
      Tendsto (fun t : ℝ => ∑' n : ℤ, (t : ℂ)^n * Z n f) (𝓝[<] 1) (𝓝 (C m f)) by
    refine ⟨?_, main⟩
    intro f h
    have ht : IsCompact (tsupport (f.val : X → ℂ)) := (hc f.val).mp f.property
    have hfin := (ht.image_of_continuousOn (hv.mono h)).finite_of_discrete
    have hs : Function.support (a f) ⊆ ⋃ n ∈ hfin.toFinset, S n := by
      intro x hx
      have hx' : x ∈ tsupport (f.val : X → ℂ) := by
        apply subset_tsupport
        exact left_ne_zero_of_mul (show f.val x * (∏ i, θ i x) ≠ 0 from hx)
      exact Set.mem_iUnion₂.mpr ⟨v x, hfin.mem_toFinset.mpr ⟨x,hx',rfl⟩, h hx', rfl⟩
    have hI := (integrableOn_iff_integrable_of_support_subset (μ := μ) hs).mp
      (integrableOn_finset_iUnion.mpr fun n _ => (hz n f).1)
    have r := main f hI.integrableOn
    exact ⟨hfin, r.1, r.2.1⟩
  intro f hI
  have hm (n : ℤ) : MeasurableSet (S n) :=
    (hv.isOpen_inter_preimage ho (isOpen_discrete ({n} : Set ℤ))).measurableSet
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hij ((show v x = i from hx.2).symm.trans hy.2)
  have hu : (⋃ n, S n) = Ω := by
    ext x
    simp [S]
  let I := ∫ x in Ω, a f x ∂μ
  have sumZ : HasSum (fun n => Z n f) I := by
    have h := hasSum_integral_iUnion hm hd (show IntegrableOn (a f) (⋃ n, S n) μ by rwa [hu])
    rw [hu] at h
    simpa only [fun n => (hz n f).2, I] using h
  obtain ⟨l,lo⟩ := hl f
  let B := fun (t : ℝ) (n : ℤ) => (t : ℂ)^n * Z n f
  let T := fun t => ∑' n, B t n
  have tc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  have tp (n : ℤ) : Tendsto (fun t : ℝ => (t : ℂ)^n) (𝓝[<] 1) (𝓝 1) := by
    simpa using tc.zpow₀ n (Or.inl one_ne_zero)
  have pos : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))).and
      self_mem_nhdsWithin
  have dom : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ n, ‖B t n‖ ≤ 2 * ‖Z n f‖ := by
    filter_upwards [pos, (tp l).norm.eventually (gt_mem_nhds (by norm_num : ‖(1:ℂ)‖ < 2))]
      with t ht hb n
    by_cases h : n < l
    · have e : Z n f = 0 := by
        rw [(hz n f).2]
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro x hx
        simp [a, lo n h x hx]
      simp [B,e]
    unfold B
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have et : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    rw [show n = l + ((n-l).toNat : ℤ) by omega, zpow_add₀ et, norm_mul, zpow_natCast, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.le))).trans
        (le_of_lt hb)
  have bound := sumZ.summable.norm.mul_left (2 : ℝ)
  have lim : Tendsto T (𝓝[<] 1) (𝓝 I) := by
    rw [← sumZ.tsum_eq]
    simpa only [T, tsum_apply] using tendsto_tsum_of_dominated_convergence (f := B) (g := fun n => Z n f) (𝓕 := 𝓝[<] (1 : ℝ)) bound
      (fun n => by simpa [B] using (tp n).mul_const (Z n f)) dom
  have ident : ∀ᶠ t : ℝ in 𝓝[<] 1, F f t = ((t:ℂ)-1)^m * T t := by
    filter_upwards [dom, pos, tc.eventually (hH.continuousAt.eventually_ne hn)] with t hb ht hh
    have et := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hs : HasSum (B t) (T t) := (Summable.of_norm_bounded bound hb).hasSum
    have shift (j : ℕ) : HasSum (fun n : ℤ => q j * Z (n-j) f * (t:ℂ)^n)
        (q j * (t:ℂ)^j * T t) := by
      apply (Equiv.addRight (j:ℤ)).hasSum_iff.mp
      simpa [Function.comp_def, B, zpow_add₀ et, mul_comm, mul_assoc, mul_left_comm] using
        hs.mul_left (q j * (t:ℂ)^j)
    have e : num f t = Q t * T t := by
      unfold num Q
      simp only [pe, Finset.sum_mul]
      exact (hasSum_sum (s := s) fun j _ => shift j).tsum_eq
    unfold F
    rw [e, hQ]
    rw [mul_right_comm, mul_div_cancel_right₀ _ hh]
  let D := fun j : ℕ => (Function.swap dslope (1:ℂ))^[j] (F f)
  have cd (j : ℕ) : C j f = D j 1 := by
    unfold D
    rw [← ((hp f).has_fpower_series_iterate_dslope_fslope j).coeff_zero 1,
      ← coeff, coeff_iterate_fslope, zero_add]
    <;> rfl
  have step (j : ℕ) (hj : j ≤ m) (prev : ∀ i < j, C i f = 0) :
      C j f = (0:ℂ)^(m-j) * I := by
    rw [cd]
    have hcont : ContinuousAt (D j) 1 :=
      ((hp f).has_fpower_series_iterate_dslope_fslope j).continuousAt
    apply tendsto_nhds_unique (hcont.tendsto.comp tc)
    have hlim := (((tc.sub_const 1).pow (m-j)).mul lim)
    rw [sub_self] at hlim
    apply hlim.congr'
    filter_upwards [ident,pos] with t he ht
    have ne : (t:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.2.ne)
    apply mul_left_cancel₀ (pow_ne_zero j ne)
    change ((t:ℂ)-1)^j * (((t:ℂ)-1)^(m-j) * T t) = ((t:ℂ)-1)^j * D j t
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, ← he]
    exact (pow_sub_smul_iterate_dslope_of_zero (f := F f) (a := (1:ℂ)) j
      (fun i hi' => (cd i).symm.trans (prev i hi')) (t:ℂ)).symm
  have zero : ∀ j < m, C j f = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      rw [step j hj.le (fun i hi' => ih i hi' (hi'.trans hj)), zero_pow (by omega : m-j ≠ 0), zero_mul]
  have eq : C m f = I := by simpa using step m le_rfl zero
  refine ⟨zero, eq, ?_⟩
  rw [eq]
  exact lim
