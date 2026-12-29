import Mathlib

theorem Conjectures.EdgePublic.HcSemisimpleSliceDescentAndDiscriminants : (by
  classical
  exact ((∀ (F L M:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [IsUltrametricDist F] [NormedAddCommGroup L] [NormedSpace F L]
 [FiniteDimensional F L] [NormedAddCommGroup M] [NormedSpace F M]
 [FiniteDimensional F M] (A:L ≃L[F] L)
 (D:((L×M)×M) →L[F] (L×M)) (Φ:((L×M)×M) → L×M),
 AnalyticAt F Φ 0 → HasStrictFDerivAt Φ D 0 →
 (∀ z h x,D ((z,h),x)=(A z,x)) →
 Function.Surjective D ∧
 ∃ c:OpenPartialHomeomorph ((L×M)×M) ((L×M)×LinearMap.ker D.toLinearMap),
 (0:((L×M)×M))∈c.source ∧ c 0=(Φ 0,0) ∧
 (∀ y∈c.source,(c y).1=Φ y) ∧ AnalyticOnNhd F c c.source ∧
 AnalyticOnNhd F c.symm c.target) ∧
(∀ (E P:Type) [NormedAddCommGroup E] [NormedAddCommGroup P]
 [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [BorelSpace P]
 [SecondCountableTopology E] [SecondCountableTopology P]
 (μ:MeasureTheory.Measure E) (ν:MeasureTheory.Measure P)
 [MeasureTheory.IsLocallyFiniteMeasure μ] [MeasureTheory.IsLocallyFiniteMeasure ν]
 [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν] (w:E → ℂ),
 MeasureTheory.LocallyIntegrable w μ →
 MeasureTheory.LocallyIntegrable (fun x:E×P => w x.1) (μ.prod ν)) ∧
(∀ (H M G:Type) [Group G] [AddCommGroup H] [Module ℂ H]
 [AddCommGroup M] [Module ℂ M]
 (ρ:G → Module.End ℂ (TensorProduct ℂ H M))
 (haar:H →ₗ[ℂ] ℂ) (a:H) (W:TensorProduct ℂ H M →ₗ[ℂ] ℂ)
 (p:TensorProduct ℂ H M →ₗ[ℂ] M),
 haar a=1 →
 (∀ h m,p (TensorProduct.tmul ℂ h m)=haar h • m) →
 LinearMap.ker p=Submodule.span ℂ {x | ∃ g v,x=ρ g v-v} →
 (∀ g v,W (ρ g v)=W v) →
 ∃! D:M →ₗ[ℂ] ℂ,D.comp p=W) ∧
(∀ (F E:Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 (A T:Module.End F E),
 A*T=T*A → (∀ x:E,x≠0 → ‖A x-x‖<‖x‖) →
 (∀ x∈LinearMap.ker T,A x∈LinearMap.ker T) ∧
 (∀ x∈LinearMap.range T,A x∈LinearMap.range T) ∧
 ∃ R:Module.End F (LinearMap.range T),
 (∀ x,(R x).val=A x.val) ∧ ‖LinearMap.det R‖=1 ∧
 ∀ B:Module.End F (LinearMap.range T),
 ‖LinearMap.det (R*B)‖=‖LinearMap.det B‖) ∧
(∀ (F E:Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] (d:ℕ)
 (J:E → Matrix (Fin d) (Fin d) F),
 ContinuousAt J 0 → Matrix.det (J 0)≠0 →
 ∃ U:Set E,IsOpen U ∧ 0∈U ∧ ∀ x∈U,‖Matrix.det (J x)‖=‖Matrix.det (J 0)‖) ∧
(∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 (d:ℕ) (A B R:Matrix (Fin d) (Fin d) F) (a DG DM:F),
 (∀ i j,‖A i j-(if i=j then 1 else 0)‖<1) → A*B=R →
 a≠0 → DG=a*Matrix.det B → DM=Matrix.det R →
 ‖DG‖=‖a‖*‖DM‖ ∧ (DG≠0 ↔ DM≠0)) ∧
(∀ (X G:Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
 [Group G] (act:G → X ≃ₜ X) (U:Set X) (w:X → ℂ)
 (μ:MeasureTheory.Measure X),
 IsOpen U → IsClosed U → (∀ g x,x∈U ↔ act g x∈U) →
 MeasureTheory.LocallyIntegrableOn w U μ →
 (∀ g x,x∈U → w (act g x)=w x) →
 let ext:=U.indicator w
 MeasureTheory.LocallyIntegrable ext μ ∧
 (∀ g x,ext (act g x)=ext x) ∧ (∀ x∈U,ext x=w x)) ∧
∀ (X:Type) [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (μ:MeasureTheory.Measure X) [MeasureTheory.IsLocallyFiniteMeasure μ]
 (Ω:Set X) (f g:X → ℂ),
 IsOpen Ω → (∀ x∈Ω,∃ U:Set X,IsOpen U ∧ x∈U ∧ U⊆Ω ∧
   ∀ y∈U,f y=f x ∧ g y=g x) →
 (∀ x∈Ω,∀ U∈nhds x,∃ K:Set X,IsCompact K ∧ IsOpen K ∧ x∈K ∧ K⊆U ∩ Ω) →
 (∀ K:Set X,IsOpen K → K.Nonempty → 0<μ K) →
 (∀ K:Set X,IsCompact K → IsOpen K → K⊆Ω →
   (∫ x in K,f x ∂μ)=(∫ x in K,g x ∂μ)) →
 ∀ x∈Ω,f x=g x)) := by
  classical
  have smallSum : ∀ {F I : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
      (s : Finset I) (f : I → F) (r : ℝ), 0 < r → (∀ i ∈ s, ‖f i‖ < r) →
      ‖∑ i ∈ s, f i‖ < r := by
    intro F I _ _ s f r hr
    induction s using Finset.induction_on with
    | empty => simp [hr]
    | @insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (h i (by simp)) (ih fun j hj => h j (by simp [hj])))
  have same : ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
      {x y : F}, ‖x-y‖ < ‖y‖ → ‖x‖ = ‖y‖ := by
    intro F _ _ x y h
    have he : ‖x‖ = ‖-y‖ := IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (by rw [← sub_eq_add_neg, norm_neg]; exact h.trans_le (le_max_right _ _))
    simpa using he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F L M _ _ _ _ _ _ _ _ _ A D Φ ha hd h
    letI := FiniteDimensional.completeSpace F L
    letI := FiniteDimensional.completeSpace F M
    let S : L × M →ₗ[F] ((L × M) × M) :=
      { toFun := fun y => ((A.symm y.1, 0), y.2)
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    have hs (y : L × M) : D (S y) = y := by
      change D ((A.symm y.1, 0), y.2) = y
      simp [h]
    refine ⟨fun y => ⟨S y, hs y⟩, ?_⟩
    let K := LinearMap.ker D.toLinearMap
    let P := (LinearMap.id - S.comp D.toLinearMap).codRestrict K (by
      intro x
      change D (x - S (D x)) = 0
      rw [map_sub, hs, sub_self])
    let e : ((L × M) × M) ≃ₗ[F] ((L × M) × K) :=
      { D.toLinearMap.prod P with
        invFun := fun y => S y.1 + y.2.val
        left_inv := by intro x; change S (D x) + (x - S (D x)) = x; abel
        right_inv := by
          rintro ⟨y, k⟩
          have hk : D k.val = 0 := k.property
          apply Prod.ext
          · change D (S y + k.val) = y
            rw [map_add, hs, hk, add_zero]
          · apply Subtype.ext
            change S y + k.val - S (D (S y + k.val)) = k.val
            rw [map_add, hs, hk, add_zero]; abel }
    let C := e.toContinuousLinearEquiv
    let Q := P.toContinuousLinearMap
    let f := fun x => (Φ x, Q x)
    have hf : HasStrictFDerivAt f C.toContinuousLinearMap 0 :=
      hd.prodMk Q.hasStrictFDerivAt
    let c := hf.toOpenPartialHomeomorph f
    have hc : 0 ∈ c.source := hf.mem_toOpenPartialHomeomorph_source
    have hb : AnalyticAt F c 0 := ha.prod (Q.analyticAt _)
    have hi : AnalyticAt F c.symm (c 0) :=
      c.analyticAt_symm' hc hb (i := C) hf.hasFDerivAt.fderiv
    let U := {x | AnalyticAt F c x} ∩ c.source ∩ c ⁻¹' {y | AnalyticAt F c.symm y}
    have hu : U ∈ nhds 0 :=
      Filter.inter_mem (Filter.inter_mem hb.eventually_analyticAt (c.open_source.mem_nhds hc))
        (hb.continuousAt.preimage_mem_nhds hi.eventually_analyticAt)
    refine ⟨c.restrOpen (interior U) isOpen_interior, ⟨hc, mem_interior_iff_mem_nhds.mpr hu⟩,
      ?_, fun _ _ => rfl, fun x hx => (interior_subset hx.2).1.1, ?_⟩
    · change (Φ 0, Q 0) = _
      rw [map_zero]
    · intro y hy
      have ht : y ∈ c.target := hy.1
      have ht' : c.symm y ∈ interior U := hy.2
      have hh : AnalyticAt F c.symm (c (c.symm y)) := (interior_subset ht').2
      rw [c.right_inv ht] at hh
      exact hh
  · intro E P _ _ _ _ _ _ _ _ μ ν _ _ _ _ w hw x
    obtain ⟨s, hs, hi⟩ := hw x.1
    obtain ⟨t, ht, ho, hf⟩ := ν.exists_isOpen_measure_lt_top x.2
    letI : MeasureTheory.IsFiniteMeasure (ν.restrict t) :=
      ⟨by simpa using hf⟩
    refine ⟨s ×ˢ t, prod_mem_nhds hs (ho.mem_nhds ht), ?_⟩
    rw [MeasureTheory.IntegrableOn, ← MeasureTheory.Measure.prod_restrict]
    exact (show MeasureTheory.Integrable w (μ.restrict s) from hi).comp_fst _
  · intro H M G _ _ _ _ _ ρ haar a W p ha hp hk hw
    let q := TensorProduct.mk ℂ H M a
    have hq (m : M) : p (q m) = m := by
      change p (TensorProduct.tmul ℂ a m) = m
      rw [hp, ha, one_smul]
    have sub : LinearMap.ker p ≤ LinearMap.ker W := by
      rw [hk]
      apply Submodule.span_le.mpr
      rintro _ ⟨g,v,rfl⟩
      change W (ρ g v - v) = 0
      rw [map_sub, hw, sub_self]
    refine ⟨W.comp q, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      exact sub_eq_zero.mp (by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub]
        apply (LinearMap.mem_ker.mp (sub (show q (p x) - x ∈ LinearMap.ker p by
          rw [LinearMap.mem_ker, map_sub, hq, sub_self]))))
    · intro D hD
      apply LinearMap.ext
      intro m
      simpa only [LinearMap.comp_apply, hq] using LinearMap.congr_fun hD (q m)
  · intro F E _ _ _ _ _ _ _ A T hc ha
    have comm (x : E) : A (T x) = T (A x) := LinearMap.congr_fun hc x
    have hr : ∀ x ∈ LinearMap.range T, A x ∈ LinearMap.range T := by
      rintro _ ⟨x,rfl⟩
      exact ⟨A x, (comm x).symm⟩
    refine ⟨?_, hr, ?_⟩
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← comm, hx, map_zero]
    let V := LinearMap.range T
    let R : Module.End F V := A.restrict hr
    have hR (x : V) (hx : x ≠ 0) : ‖R x - x‖ < ‖x‖ :=
      ha x.val (fun e => hx (Subtype.ext e))
    suffices unit : ‖LinearMap.det R‖ = 1 by
      refine ⟨R, fun _ => rfl, unit, fun B => ?_⟩
      rw [map_mul, norm_mul, unit, one_mul]
    letI : ProperSpace V := FiniteDimensional.proper F V
    let I := Fin (Module.finrank F V)
    let b : Module.Basis I F V := Module.finBasis F V
    let D := b.det.toMultilinearMap
    let m := fun v : I → V => ‖D v‖
    have cm : Continuous m := by
      apply Continuous.norm
      change Continuous (fun v : I → V => (b.toMatrix v).det)
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
    let s := Metric.closedBall (0 : I → V) ‖(b : I → V)‖
    have cs : IsCompact s := isCompact_closedBall _ _
    have bs : (b : I → V) ∈ s := by simp [s]
    obtain ⟨u, hu, maxu⟩ := cs.exists_isMaxOn ⟨_,bs⟩ cm.continuousOn
    have pos : 0 < m u := lt_of_lt_of_le (by change 0 < ‖(b.toMatrix b).det‖; rw [b.toMatrix_self, Matrix.det_one, norm_one]; exact zero_lt_one) (maxu bs)
    let l := fun v : I → V => ∑ i, ‖v i‖
    have cl : Continuous l := by unfold l; fun_prop
    obtain ⟨v, ⟨hv, eq⟩, minv⟩ :=
      (cs.inter_right (isClosed_eq cm (continuous_const (y := m u)))).exists_isMinOn
        ⟨u, hu, rfl⟩ cl.continuousOn
    change m v = m u at eq
    have pv : 0 < m v := eq.symm ▸ pos
    let w : I → V := fun i => R (v i) - v i
    have hw (i : I) : ‖w i‖ < ‖v i‖ := by
      apply hR
      intro hz
      exact pv.ne' (by unfold m; rw [D.map_coord_zero i hz, norm_zero])
    have bound (t : Finset I) (ht : t ≠ ∅) : m (t.piecewise w v) < m v := by
      let z := t.piecewise w v
      have hz (i : I) : ‖z i‖ ≤ ‖v i‖ := by
        by_cases hi : i ∈ t
        · simpa [z, hi] using (hw i).le
        · simp [z, hi]
      have zs : z ∈ s := by
        simp only [s, Metric.mem_closedBall, dist_zero_right] at hv ⊢
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
          (hz i).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mp hv i)
      refine lt_of_le_of_ne ((maxu zs).trans_eq eq.symm) ?_
      intro he
      have le : l v ≤ l z := minv (show z ∈ s ∩ {x | m x = m u} from ⟨zs, he.trans eq⟩)
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
      exact le.not_gt (Finset.sum_lt_sum (fun j _ => hz j)
        ⟨i, Finset.mem_univ _, by simpa [z, hi] using hw i⟩)
    have hdet : ‖D (w + v)‖ = ‖D v‖ := by
      apply same
      rw [D.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset I))]
      simp only [Finset.piecewise_empty, add_sub_cancel_left]
      exact smallSum _ _ _ pv fun t ht => bound t (Finset.mem_erase.mp ht).1
    have hvw : w + v = R ∘ v := by funext i; simp [w]
    rw [hvw] at hdet
    change ‖b.det (R ∘ v)‖ = ‖b.det v‖ at hdet
    rw [b.det_comp, norm_mul] at hdet
    exact mul_right_cancel₀ pv.ne' (hdet.trans (one_mul (m v)).symm)
  · intro F E _ _ _ _ _ _ d J hj hn
    have hc : ContinuousAt (fun x => (J x).det) 0 :=
      (continuous_id.matrix_det.continuousAt.comp hj)
    have hh : ∀ᶠ x in nhds (0 : E), ‖(J x).det - (J 0).det‖ < ‖(J 0).det‖ :=
      ((hc.sub continuousAt_const).norm).eventually
        (gt_mem_nhds (by simpa using norm_pos_iff.mpr hn))
    exact ⟨interior {x | ‖(J x).det - (J 0).det‖ < ‖(J 0).det‖}, isOpen_interior, mem_interior_iff_mem_nhds.mpr hh,
      fun x hx => same (interior_subset hx)⟩
  · intro F _ _ d A B R a DG DM h he ha hg hm
    subst R
    subst DG
    subst DM
    have diag (i) : ‖A i i‖ = 1 := by
      simpa using same (x := A i i) (y := 1) (by simpa using h i i)
    have off (i j) (hij : i ≠ j) : ‖A i j‖ < 1 := by simpa [hij] using h i j
    have le (i j) : ‖A i j‖ ≤ 1 := by
      by_cases hij : i = j
      · subst j; exact (diag i).le
      exact (off i j hij).le
    have unit : ‖A.det‖ = 1 := by
      rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d)))]
      simp only [map_one, one_smul, Equiv.Perm.one_apply]
      have hp : ‖∏ i, A i i‖ = 1 := by rw [norm_prod]; simp [diag]
      refine Eq.trans (same ?_) hp
      rw [add_sub_cancel_left, hp]
      apply smallSum _ _ _ zero_lt_one
      intro σ hs
      have ne := (Finset.mem_erase.mp hs).1
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! heq
        exact ne (Equiv.ext heq)
      have aux (s : Finset (Fin d)) : ‖∏ j ∈ s, A (σ j) j‖ ≤ 1 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, norm_mul]
          exact mul_le_one₀ (le _ _) (norm_nonneg _) ih
      have lt : ‖∏ j, A (σ j) j‖ < 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (aux _)).trans_lt (off _ _ hi)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using lt
    have nz : A.det ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
    simp [Matrix.det_mul, norm_mul, unit, ha, nz]
  · intro X G _ _ _ _ act U w μ ho hc hact hw hinv
    dsimp only
    refine ⟨?_, ?_, fun x hx => Set.indicator_of_mem hx _⟩
    · intro x
      obtain ⟨s,hs,hi⟩ :=
        (MeasureTheory.locallyIntegrableOn_iff_locallyIntegrable_restrict hc).mp hw x
      obtain ⟨t,ht,hto,htx⟩ := mem_nhds_iff.mp hs
      refine ⟨t,hto.mem_nhds htx,?_⟩
      have hi' := hi.mono_set ht
      rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_restrict hto.measurableSet] at hi'
      rw [MeasureTheory.IntegrableOn, MeasureTheory.integrable_indicator_iff ho.measurableSet,
        MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_restrict ho.measurableSet,
        Set.inter_comm]
      exact hi'
    · intro g x
      by_cases hx : x ∈ U
      · simp [hx, (hact g x).mp hx, hinv g x hx]
      · simp [hx, mt (hact g x).mpr hx]
  · intro X _ _ _ _ μ _ Ω f g _ hl hb hp he x hx
    obtain ⟨U,ho,hu,_,hc⟩ := hl x hx
    obtain ⟨K,hk,hko,hxk,hs⟩ := hb x hx U (ho.mem_nhds hu)
    have eq := he K hk hko (fun y hy => (hs hy).2)
    have ef : Set.EqOn f (fun _ => f x) K := fun y hy => (hc y (hs hy).1).1
    have eg : Set.EqOn g (fun _ => g x) K := fun y hy => (hc y (hs hy).1).2
    rw [MeasureTheory.setIntegral_congr_fun hko.measurableSet ef,
      MeasureTheory.setIntegral_congr_fun hko.measurableSet eg,
      MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const] at eq
    have hn : μ.real K ≠ 0 :=
      (ENNReal.toReal_pos (hp K hko ⟨x,hxk⟩).ne' hk.measure_lt_top.ne).ne'
    rw [Complex.real_smul, Complex.real_smul] at eq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn) eq
