import Mathlib

theorem Conjectures.EdgePublic.HcCompactDirectionsNecessaryCriterion : (by
  classical
  exact ((∀ (F E:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 (π:F) (N:Set E),
 0<‖π‖ → ‖π‖<1 → IsClosed N → 0∈N →
 (∀ (t:F),t≠0 → ∀ X:E,(t • X∈N ↔ X∈N)) →
 ∀ ξ₀:E,ξ₀∉N → ∃ V:Set E,IsOpen V ∧ IsCompact V ∧ ξ₀∈V ∧ Disjoint V N ∧
 ∀ K:Set E,IsCompact K → ∃ k₀:ℕ,∀ k≥k₀,∀ ξ∈V,
   Disjoint ((fun Z:E => Z-π^(-(k:ℤ)) • ξ) '' K) N) ∧
∀ (F E:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [MeasurableSpace E] [BorelSpace E]
 (ν:MeasureTheory.Measure E) [ν.IsAddHaarMeasure]
 (π:F) (ψ:F → ℂ) (B:E →ₗ[F] E →ₗ[F] F)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
 (osc:T → ℕ → E → T) (D:T →ₗ[ℂ] ℂ) (N:Set E)
 (r:ℕ) (O:Fin r → Set E) (μ:Fin r → MeasureTheory.Measure E),
 0<‖π‖ → ‖π‖<1 → IsLocallyConstant ψ → ψ 0=1 →
 (∀ x y,ψ (x+y)=ψ x*ψ y) → (∀ x,‖ψ x‖=1) →
 IsClosed N → 0∈N → (∀ t:F,t≠0 → ∀ X:E,(t • X∈N ↔ X∈N)) →
 (∀ a,a∈T ↔ HasCompactSupport (a:E → ℂ)) →
 (∀ a ξ,(ft a).val ξ=∫ X,a.val X*ψ (B ξ X) ∂ν) →
 (∀ a k ξ X,(osc a k ξ).val X=a.val X*ψ (π^(-(k:ℤ))*B ξ X)) →
 (∀ i,O i⊆N ∧ μ i ((O i)ᶜ)=0 ∧ MeasureTheory.IsLocallyFiniteMeasure (μ i)) →
 (∀ a k ξ Z,(ft (osc a k ξ)).val Z=(ft a).val (Z+π^(-(k:ℤ)) • ξ)) ∧
 (∀ a k ξ,tsupport ((ft (osc a k ξ)).val:E → ℂ)=
   (fun Z:E => Z-π^(-(k:ℤ)) • ξ) '' tsupport ((ft a).val:E → ℂ)) ∧
 ((∃ Ω:Set E,IsOpen Ω ∧ 0∈Ω ∧ ∃ c:Fin r → ℂ,
   ∀ a:T,tsupport (a.val:E → ℂ)⊆Ω →
     D a=∑ i,c i*(∫ X,(ft a).val X ∂μ i)) →
   (∀ ξ₀:E,ξ₀∉N → ∃ Ω V:Set E,
     IsOpen Ω ∧ IsCompact Ω ∧ 0∈Ω ∧
     IsOpen V ∧ IsCompact V ∧ ξ₀∈V ∧ Disjoint V N ∧
     ∀ a:T,tsupport (a.val:E → ℂ)⊆Ω →
       ∃ k₀:ℕ,∀ k≥k₀,∀ ξ∈V,D (osc a k ξ)=0) ∧
   ∀ L:Set E,IsCompact L → Disjoint L N → ∃ Ω:Set E,
     IsOpen Ω ∧ IsCompact Ω ∧ 0∈Ω ∧
     ∀ a:T,tsupport (a.val:E → ℂ)⊆Ω →
       ∃ k₀:ℕ,∀ k≥k₀,∀ ξ∈L,D (osc a k ξ)=0))) := by
  classical
  have small (F E : Type) [NontriviallyNormedField F] [ProperSpace F]
      [IsUltrametricDist F] [NormedAddCommGroup E] [NormedSpace F E]
      [FiniteDimensional F E] (U : Set E) (hu : IsOpen U) (x : E) (hx : x ∈ U) :
      ∃ V : Set E, IsOpen V ∧ IsCompact V ∧ x ∈ V ∧ V ⊆ U := by
    let e := (Module.finBasis F E).equivFunL.toHomeomorph
    obtain ⟨d, hd, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((hu.preimage e.symm.continuous).mem_nhds (x := e x) (by simpa using hx))
    refine ⟨e.symm '' Metric.closedBall (e x) d,
      e.symm.isOpenMap _ (IsUltrametricDist.isOpen_closedBall _ hd.ne'),
      (isCompact_closedBall _ _).image e.symm.continuous,
      ⟨e x, Metric.mem_closedBall_self hd.le, e.symm_apply_apply x⟩, ?_⟩
    exact Set.image_subset_iff.mpr hs
  have escape (F E : Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
      [NormedSpace F E] (π : F) (hp : 0 < ‖π‖) (hl : ‖π‖ < 1)
      (N : Set E) (hn : IsClosed N)
      (hc : ∀ t : F, t ≠ 0 → ∀ X : E, t • X ∈ N ↔ X ∈ N)
      (L : Set E) (hlc : IsCompact L) (hdis : Disjoint L N)
      (K : Set E) (hk : IsCompact K) :
      ∃ m : ℕ, ∀ k ≥ m, ∀ ξ ∈ L,
        Disjoint ((fun Z : E => Z - π^(-(k:ℤ)) • ξ) '' K) N := by
    let f : F × E × E → E := fun p => p.2.1 - p.1 • p.2.2
    have ho : IsOpen (f ⁻¹' Nᶜ) := hn.isOpen_compl.preimage (by unfold f; fun_prop)
    have hs : ({0} : Set F) ×ˢ (L ×ˢ K) ⊆ f ⁻¹' Nᶜ := by
      rintro ⟨t, x, z⟩ ⟨ht, hx, _⟩
      change t = 0 at ht
      change x - t • z ∉ N
      simpa [ht] using (show x ∉ N from Set.disjoint_left.mp hdis hx)
    obtain ⟨u, v, hu, _, h0, hv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton (hlc.prod hk) ho hs
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hl).eventually
        (hu.mem_nhds (h0 (Set.mem_singleton 0))))
    refine ⟨m, fun k hkm ξ hξ => Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hne : π ^ k ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hp)
    have hb := (hc _ (neg_ne_zero.mpr hne) _).mpr hmem
    have hout : ξ - π ^ k • z ∉ N :=
      @huv (π ^ k, ξ, z) ⟨hm k hkm, hv ⟨hξ, hz⟩⟩
    apply hout
    rw [neg_smul, smul_sub, zpow_neg, zpow_natCast, smul_inv_smul₀ hne, neg_sub] at hb
    exact hb
  constructor
  · intro F E _ _ _ _ _ _ π N hp hl hn _ hc x hx
    obtain ⟨V, ho, hv, h, hs⟩ := small F E _ hn.isOpen_compl x hx
    have hd : Disjoint V N := Set.disjoint_left.mpr fun _ hy => hs hy
    exact ⟨V, ho, hv, h, hd, escape F E π hp hl N hn hc V hv hd⟩
  intro F E _ _ _ _ _ _ _ _ ν _ π ψ B T ft osc D N r O μ hp hl _ _ hadd _ hn _ hc ht hf hos hμ
  have shift (a : T) (k : ℕ) (ξ Z : E) :
      (ft (osc a k ξ)).val Z = (ft a).val (Z + π^(-(k:ℤ)) • ξ) := by
    rw [hf, hf]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with X
    simp only [hos, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hadd]
    ring
  have supp (a : T) : tsupport (a.val : E → ℂ) = Function.support (a.val : E → ℂ) := by
    exact (a.val.isLocallyConstant.isOpen_fiber 0).isClosed_compl.closure_eq
  have trans (a : T) (k : ℕ) (ξ : E) :
      tsupport ((ft (osc a k ξ)).val : E → ℂ) =
      (fun Z : E => Z - π^(-(k:ℤ)) • ξ) '' tsupport ((ft a).val : E → ℂ) := by
    rw [supp, supp]
    ext x
    simp only [Function.mem_support, shift, Set.mem_image]
    constructor
    · exact fun h => ⟨_, h, add_sub_cancel_right _ _⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  refine ⟨shift, trans, ?_⟩
  rintro ⟨U, hu, h0, c, hd⟩
  obtain ⟨W, hw, hwc, hw0, hwu⟩ := small F E U hu 0 h0
  have vanish (L : Set E) (hlc : IsCompact L) (hdis : Disjoint L N)
      (a : T) (ha : tsupport (a.val : E → ℂ) ⊆ W) :
      ∃ m : ℕ, ∀ k ≥ m, ∀ ξ ∈ L, D (osc a k ξ) = 0 := by
    obtain ⟨m, hm⟩ := escape F E π hp hl N hn hc L hlc hdis
      (tsupport ((ft a).val : E → ℂ)) ((ht _).mp (ft a).property)
    refine ⟨m, fun k hk ξ hξ => ?_⟩
    have sub : tsupport ((osc a k ξ).val : E → ℂ) ⊆ U := by
      rw [supp] at ha ⊢
      intro x hx
      apply hwu
      apply ha
      simp only [Function.mem_support, hos] at hx ⊢
      exact left_ne_zero_of_mul hx
    rw [hd _ sub]
    apply Finset.sum_eq_zero
    intro i _
    have hz : (fun x => (ft (osc a k ξ)).val x) =ᵐ[μ i] (fun _ => (0 : ℂ)) := by
      have hi : ∀ᵐ x ∂μ i, x ∈ O i := MeasureTheory.ae_iff.mpr (hμ i).2.1
      filter_upwards [hi] with x hx
      by_contra h
      have hx' : x ∈ tsupport ((ft (osc a k ξ)).val : E → ℂ) := by
        rw [supp]
        exact h
      rw [trans] at hx'
      exact Set.disjoint_left.mp (hm k hk ξ hξ) hx' ((hμ i).1 hx)
    rw [MeasureTheory.integral_congr_ae hz]
    simp
  constructor
  · intro x hx
    obtain ⟨V, ho, hv, h, hs⟩ := small F E _ hn.isOpen_compl x hx
    have hdis : Disjoint V N := Set.disjoint_left.mpr fun _ hy => hs hy
    exact ⟨W, V, hw, hwc, hw0, ho, hv, h, hdis, vanish V hv hdis⟩
  · intro L hlc hdis
    exact ⟨W, hw, hwc, hw0, vanish L hlc hdis⟩
