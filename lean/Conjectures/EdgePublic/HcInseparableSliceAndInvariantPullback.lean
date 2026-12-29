import Mathlib

open MeasureTheory MeasureTheory.Measure Filter Topology

theorem Conjectures.EdgePublic.HcInseparableSliceAndInvariantPullback : (by
  classical
  exact ((∀ (L Z Y X G H : Type) [NontriviallyNormedField L] [CompleteSpace L]
      [NormedAddCommGroup Z] [NormedSpace L Z] [FiniteDimensional L Z]
      [NormedAddCommGroup Y] [NormedSpace L Y] [FiniteDimensional L Y]
      [NormedAddCommGroup X] [NormedSpace L X] [FiniteDimensional L X]
      [Group G] [Group H] [MulAction H X],
      let V := Z × Y × X
      let W := V × Y × X
      ∀ (S N : Bool → Z →ₗ[L] Z) (h : H →* G)
        [MulAction G V] (s : Z → G) (x₀ : G) (X₀ : V)
        (γJ : Y → G) (γH : X → G) (coord : G → V)
        (inclY : Y →ₗ[L] V) (inclX : X →ₗ[L] V)
        (fullD : Bool → G → Y → X → W →ₗ[L] V),
        let slice := fun (b : Bool) (u : V) =>
          if b then coord (s u.1 * (x₀ * γJ u.2.1 * γH u.2.2) * (s u.1)⁻¹)
          else s u.1 • (X₀ + inclY u.2.1 + inclX u.2.2)
        s 0 = 1 → γJ 0 = 1 → γH 0 = 1 →
        (∀ b, IsNilpotent (N b) ∧ S b*N b=N b*S b) →
        Function.Bijective (S false) → Function.Bijective (S true - (1 : Module.End L Z) : Module.End L Z) →
        let D : Bool → Module.End L Z := fun b => if b then S b*(1+N b)-1 else S b+N b
        (∀ b, AnalyticAt L (slice b) 0) →
        (∀ b (u : V), fderiv L (slice b) 0 u = (D b u.1,u.2)) →
        (∀ b, ∃ O : Set (Y × X), IsOpen O ∧ (0:Y × X) ∈ O ∧
          (∀ z ∈ O, ∃ A : V →ₗ[L] W, ∀ u : V,
            fullD b 1 z.1 z.2 (A u) = fderiv L (slice b) (0,z) u) ∧
          ∀ g y x, (y,x) ∈ O → ∀ u : H, ∃ (A : W ≃ₗ[L] W) (B : V ≃ₗ[L] V),
          ∀ v, fullD b (g*(h u)⁻¹) y (u • x) (A v) = B (fullD b 1 y x v)) →
        ∀ b, Function.Bijective (D b) ∧ Function.Bijective (fderiv L (slice b) 0) ∧
        (∃ (U T : Set V) (inv : V → V), IsOpen U ∧ IsOpen T ∧ (0:V) ∈ U ∧
          Set.BijOn (slice b) U T ∧ Set.InvOn inv (slice b) U T ∧
          AnalyticOnNhd L (slice b) U ∧ AnalyticOnNhd L inv T) ∧
        ∃ (P : Set Y) (Q : Set X), IsOpen P ∧ IsOpen Q ∧ (0:Y) ∈ P ∧ (0:X) ∈ Q ∧
          ∀ g y, y ∈ P → ∀ x, (∃ u : H, ∃ v ∈ Q, x=u • v) →
            Function.Surjective (fullD b g y x)) ∧
    ∀ (G H Z Y X T : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
      [Group H] [MulAction G T] [MulAction H X]
      [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace X],
    let D := Y × X
    ∀ (μ κ : MeasureTheory.Measure G) [μ.IsHaarMeasure] [MeasureTheory.SigmaFinite μ]
      [MeasureTheory.IsProbabilityMeasure κ]
      (ν : MeasureTheory.Measure D) [MeasureTheory.SigmaFinite ν]
      (σ : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure σ]
      (h : H →* G) (s : Z → G) (a : Y → X → T) (f : T → ℂ)
      (boxes : ℕ → Set D) (small : Set D),
      let A := fun (g : G) (d : D) => g • a d.1 d.2
      let move := fun (u : H) (d : D) => (d.1, u • d.2)
      let Q := fun p : G × D => f (A p.1 p.2)
      let R := fun p : Z × D => Q (s p.1,p.2)
      (∀ m, μ m=0 → κ m=0) → Measurable s → Measurable Q →
      (∀ u : H, ∀ y x, a y (u • x) = h u • a y x) →
      (∀ u, MeasureTheory.QuasiMeasurePreserving (move u) ν ν) →
      (∀ n, MeasurableSet (boxes n)) → (⋃ n, boxes n)=Set.univ →
      (∀ n, MeasureTheory.Integrable Q (κ.prod (ν.restrict (boxes n)))) →
      MeasurableSet small → MeasureTheory.Integrable R (σ.prod (ν.restrict small)) →
      (∀ g : G, ∀ᵐ p ∂μ.prod ν, Q (g*p.1,p.2)=Q p) →
      (∀ g : G, ∀ᵐ p ∂σ.prod (ν.restrict small), Q (g*s p.1,p.2)=R p) →
      let W := fun d : D => ∫ g, Q (g,d) ∂κ
      (∀ g u d, A (g*(h u)⁻¹) (move u d)=A g d) ∧
      (∀ n, MeasureTheory.Integrable W (ν.restrict (boxes n))) ∧
      (∀ᵐ p ∂μ.prod ν, Q p=W p.2) ∧
      (∀ u, ∀ᵐ d ∂ν, W (move u d)=W d) ∧
      (∀ᵐ p ∂σ.prod (ν.restrict small), R p = ∫ g, Q (g*s p.1,p.2) ∂κ) ∧
      (∀ᵐ p ∂σ.prod (ν.restrict small), R p=W p.2))) := by
  classical
  constructor
  · intro L Z Y X G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ V W S N h _ s x₀ X₀ γJ γH coord inclY inclX fullD slice _ _ _ hn hf ht D ha hd ho b
    have db : Function.Bijective (D b) := by
      apply (Module.End.isUnit_iff _).mp
      have c : Commute (S b) (N b) := (hn b).2
      cases b
      · exact (hn false).1.isUnit_add_left_of_commute ((Module.End.isUnit_iff _).mpr hf) c.symm
      · change IsUnit (S true * (1 + N true) - 1)
        rw [mul_add, mul_one, add_sub_right_comm]
        exact (c.isNilpotent_mul_left (hn true).1).isUnit_add_left_of_commute
          ((Module.End.isUnit_iff _).mpr ht) ((Commute.refl _).mul_left c.symm |>.sub_right (Commute.one_right _))
    have fb : Function.Bijective (fderiv L (slice b) 0) := by
      rw [show ⇑(fderiv L (slice b) 0) = fun u : V => (D b u.1, u.2) from funext (hd b)]
      exact (LinearEquiv.prodCongr (LinearEquiv.ofBijective _ db)
        (LinearEquiv.refl L (Y × X))).bijective
    letI : CompleteSpace (Z × Y × X) := FiniteDimensional.complete L _
    refine ⟨db, fb, ?_, ?_⟩
    · let i : V ≃L[L] V := (LinearEquiv.ofBijective (fderiv L (slice b) 0).toLinearMap fb).toContinuousLinearEquiv
      obtain ⟨p, hp⟩ := ha b
      have hi : continuousMultilinearCurryFin1 L V V (p 1) = (i : V →L[L] V) := hp.fderiv_eq.symm
      have hs : HasStrictFDerivAt (slice b) (i : V →L[L] V) 0 := hi ▸ hp.hasStrictFDerivAt
      let e : OpenPartialHomeomorph V V := hs.toOpenPartialHomeomorph _
      have he : (0 : V) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hs
      have hin := (e.hasFPowerSeriesAt_symm he hp (i := i)
        ((continuousMultilinearCurryFin1 L V V).eq_symm_apply.mpr hi)).analyticAt
      obtain ⟨U, hU, oU, zU⟩ := mem_nhds_iff.mp (ha b).eventually_analyticAt
      obtain ⟨T, hT, oT, zT⟩ := mem_nhds_iff.mp hin.eventually_analyticAt
      let B := (e.source ∩ e ⁻¹' T) ∩ U
      have ob : IsOpen B := (e.isOpen_inter_preimage oT).inter oU
      have sub : B ⊆ e.source := fun _ hx => hx.1.1
      refine ⟨B, e '' B, e.symm, ob, e.isOpen_image_of_subset_source ob sub,
        ⟨⟨he,zT⟩,zU⟩, (e.injOn.mono sub).bijOn_image, ?_, fun x hx => hU hx.2, ?_⟩
      · exact ⟨fun x hx => e.left_inv (sub hx), by
          rintro _ ⟨x,hx,rfl⟩
          exact e.right_inv (e.map_source (sub hx))⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact hT hx.1.2
    · obtain ⟨O,oO,zO,liftA,transport⟩ := ho b
      have hu : IsUnit ((fderiv L (slice b) 0).toLinearMap) := (Module.End.isUnit_iff _).mpr fb
      have hu' : IsUnit (fderiv L (slice b) 0) := by
        let i := (LinearEquiv.ofBijective _ ((Module.End.isUnit_iff _).mp hu)).toContinuousLinearEquiv
        exact ⟨⟨_, i.symm.toContinuousLinearMap, ContinuousLinearMap.ext i.apply_symm_apply,
          ContinuousLinearMap.ext i.symm_apply_apply⟩, rfl⟩
      have ev : ∀ᶠ z : Y × X in 𝓝 0, IsUnit (fderiv L (slice b) (0,z)) :=
        ((ha b).fderiv.continuousAt.comp (f := fun z : Y × X => ((0 : Z),z))
          (continuousAt_const.prodMk continuousAt_id)).preimage_mem_nhds
            (Units.isOpen.mem_nhds hu')
      obtain ⟨P,Q,opP,zP,opQ,zQ,sub⟩ := mem_nhds_prod_iff'.mp
        (show O ∩ {z | IsUnit (fderiv L (slice b) (0,z))} ∈ 𝓝 ((0:Y),(0:X)) from
          inter_mem (oO.mem_nhds zO) ev)
      refine ⟨P,Q,opP,opQ,zP,zQ,?_⟩
      rintro g y hy _ ⟨u,v,hv,rfl⟩ w
      obtain ⟨hz,un⟩ := sub (show (y,v) ∈ P ×ˢ Q from ⟨hy,hv⟩)
      obtain ⟨C,hC⟩ := liftA _ hz
      obtain ⟨A,B,eq⟩ := transport (g * h u) y v hz u
      rw [mul_inv_cancel_right] at eq
      have unitD : IsUnit (fderiv L (slice b) (0,y,v)) := un
      let t : V →L[L] V := ↑unitD.unit⁻¹
      have ht' : fderiv L (slice b) (0,y,v) * t = 1 := unitD.unit.val_inv
      have ht'' : fderiv L (slice b) (0,y,v) (t (B.symm w)) = B.symm w :=
        DFunLike.congr_fun ht' (B.symm w)
      refine ⟨A (C (t (B.symm w))), ?_⟩
      rw [eq, hC]
      exact (congrArg B ht'').trans (B.apply_symm_apply w)
  · intro G H Z Y X T _ _ _ _ _ _ _ _ _ _ _ _ _ D μ κ _ _ _ ν _ σ _ h s a f boxes small A move Q R ac ms mq equiv qm _ _ integ _ _ inv pull W
    have act : ∀ g u d, A (g*(h u)⁻¹) (move u d) = A g d := by
      intro g u d
      simp only [A, move, equiv, ← mul_smul, inv_mul_cancel_right]
    have changeMeasure {p : G → Prop} (hp : ∀ᵐ g ∂μ, p g) : ∀ᵐ g ∂κ, p g :=
      ae_iff.mpr (ac _ (ae_iff.mp hp))
    have joint : ∀ᵐ p ∂μ.prod ν, ∀ᵐ g ∂μ, Q (g*p.1,p.2) = Q p := by
      apply (ae_ae_comm (p := fun (g : G) (p : G × D) => Q (g*p.1,p.2) = Q p) ?_).mp
      · exact Eventually.of_forall inv
      · exact measurableSet_eq_fun (mq.comp ((measurable_fst.mul
          measurable_snd.fst).prodMk measurable_snd.snd)) (mq.comp measurable_snd)
    have constQ : ∀ᵐ p ∂μ.prod ν, ∀ᵐ g ∂μ, Q (g,p.2) = Q p := by
      filter_upwards [joint] with p hp
      simpa using (quasiMeasurePreserving_mul_right μ p.1⁻¹).ae hp
    have avg : ∀ᵐ p ∂μ.prod ν, Q p = W p.2 := by
      filter_upwards [constQ] with p hp
      symm
      calc
        _ = ∫ _ : G, Q p ∂κ := integral_congr_ae (changeMeasure hp)
        _ = Q p := by simp
    have sections : ∀ᵐ d ∂ν, ∀ᵐ g ∂μ, Q (g,d) = W d :=
      ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae avg)
    have mr : Measurable R := mq.comp ((ms.comp measurable_fst).prodMk measurable_snd)
    have jointR : ∀ᵐ p ∂σ.prod (ν.restrict small), ∀ᵐ g ∂κ, Q (g*s p.1,p.2) = R p := by
      apply (ae_ae_comm (p := fun (g : G) (p : Z × D) => Q (g*s p.1,p.2) = R p) ?_).mp
      · exact Eventually.of_forall pull
      · exact measurableSet_eq_fun (mq.comp ((measurable_fst.mul
          (ms.comp measurable_snd.fst)).prodMk measurable_snd.snd)) (mr.comp measurable_snd)
    refine ⟨act, fun n => (integ n).integral_prod_right, avg, ?_, ?_, ?_⟩
    · intro u
      filter_upwards [sections, (qm u).ae sections] with d hd hu
      obtain ⟨g,hg,hg'⟩ := ((changeMeasure hd).and
        (changeMeasure ((quasiMeasurePreserving_mul_right μ (h u)⁻¹).ae hu))).exists
      exact hg'.symm.trans ((congrArg f (act g u d)).trans hg)
    · filter_upwards [jointR] with p hp
      symm
      calc
        _ = ∫ _ : G, R p ∂κ := integral_congr_ae hp
        _ = R p := by simp
    · have sec : ∀ᵐ p ∂σ.prod (ν.restrict small), ∀ᵐ g ∂μ, Q (g,p.2) = W p.2 :=
        quasiMeasurePreserving_snd.ae (ae_restrict_of_ae sections)
      filter_upwards [jointR, sec] with p hp hd
      obtain ⟨g,hg,hg'⟩ := (hp.and
        (changeMeasure ((quasiMeasurePreserving_mul_right μ (s p.1)).ae hd))).exists
      exact hg.symm.trans hg'
