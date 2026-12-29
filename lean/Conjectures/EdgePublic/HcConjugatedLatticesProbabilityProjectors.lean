import Mathlib

open MeasureTheory Filter Topology

private theorem hcBox {F : Type} [NontriviallyNormedField F] [ProperSpace F]
    [IsUltrametricDist F] {r : ℕ} (p : ℝ) (hp : 0 < p) (k : Fin r → ℤ) :
    IsCompact {x : Fin r → F | ∀ i, ‖x i‖ ≤ p ^ k i} ∧
    IsOpen {x : Fin r → F | ∀ i, ‖x i‖ ≤ p ^ k i} := by
  have eq : {x : Fin r → F | ∀ i, ‖x i‖ ≤ p ^ k i} =
      Set.univ.pi (fun i => Metric.closedBall (0 : F) (p ^ k i)) := by
    ext x
    simp [Set.mem_pi, Metric.mem_closedBall, dist_zero_right]
  rw [eq]
  exact ⟨isCompact_univ_pi fun i => isCompact_closedBall _ _,
    isOpen_set_pi Set.finite_univ fun i _ =>
      IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp _).ne'⟩

private theorem hcRight {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [CompactSpace J] [T2Space J] [MeasurableSpace J] [BorelSpace J]
    (μ : Measure J) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (x : J) (f : J → ℂ) (hf : Continuous f) :
    (∫ y, f (y * x) ∂μ) = ∫ y, f y ∂μ := by
  have hm : Measurable (fun y : J => y * x) := (continuous_id.mul continuous_const).measurable
  let ν := μ.map (· * x)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h (g : J → ℝ) (hg : Continuous g) :
      (∫ y, g y ∂ν) = ∫ y, g y ∂μ := by
    have h1 : (Measure.haarScalarFactor ν μ : ℝ) = 1 := by
      rw [Measure.haarScalarFactor_eq_integral_div ν μ
        (continuous_const (y := (1 : ℝ))) (HasCompactSupport.of_compactSpace _) (by simp)]
      simp
    rw [Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport ν μ hg
      (HasCompactSupport.of_compactSpace _), integral_smul_nnreal_measure, NNReal.smul_def,
      h1, one_smul]
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ y, f y ∂ν) = _
  have q (L : ℂ →L[ℝ] ℝ) : L (∫ y, f y ∂ν) = L (∫ y, f y ∂μ) := by
    rw [← L.integral_comp_comm (hf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ← L.integral_comp_comm
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact h _ (L.continuous.comp hf)
  exact Complex.ext (q Complex.reCLM) (q Complex.imCLM)

private theorem hcExt {V : Type} [AddCommGroup V] [Module ℂ V] {u v : V}
    (h : ∀ l : Module.Dual ℂ V, l u = l v) : u = v :=
  Module.eval_apply_injective ℂ (V := V) (LinearMap.ext fun l => h l)

private theorem hcAvg {J V : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [CompactSpace J] [T2Space J] [MeasurableSpace J] [BorelSpace J]
    [AddCommGroup V] [Module ℂ V] (μ : Measure J) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (T : J → Module.End ℂ V) (P : Module.End ℂ V)
    (mul : ∀ x y, T (x*y) = T x * T y)
    (ct : ∀ (l : Module.Dual ℂ V) v, Continuous fun x => l (T x v))
    (avg : ∀ (l : Module.Dual ℂ V) v, l (P v) = ∫ x, l (T x v) ∂μ) :
    (∀ x, T x * P = P ∧ P * T x = P) ∧
    ∀ L R : Module.End ℂ V, (∀ x, L * T x * R = L * R) → L * P * R = L * R := by
  constructor
  · intro x
    constructor
    · apply LinearMap.ext
      intro v
      apply hcExt
      intro l
      change (l.comp (T x)) (P v) = l (P v)
      rw [avg, avg, ← integral_mul_left_eq_self (fun y => l (T y v)) x]
      simp only [mul, mul_apply_eq_comp, LinearMap.comp_apply]
    · apply LinearMap.ext
      intro v
      apply hcExt
      intro l
      change l (P (T x v)) = l (P v)
      rw [avg, avg, ← hcRight μ x _ (ct l v)]
      simp only [mul, mul_apply_eq_comp]
  · intro L R H
    apply LinearMap.ext
    intro v
    apply hcExt
    intro l
    change (l.comp L) (P (R v)) = l ((L * R) v)
    rw [avg]
    change (∫ x, l ((L * T x * R) v) ∂μ) = _
    simp_rw [H]
    simp

theorem Conjectures.EdgePublic.HcConjugatedLatticesProbabilityProjectors : (by
  classical
  exact ((∀ (F N:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
  [Group N] [TopologicalSpace N] (r:ℕ) (h:Fin r → ℕ) (c:Fin r → F)
  (π:Fˣ) (θ:N ≃ₜ (Fin r → F)) (d:Fˣ →* MulAut N)
  (N₀:ℕ → Subgroup N) (ψ:F → ℂ) (χ:N →* ℂˣ),
  ‖(π:F)‖<1 → (∀ i,0<h i) →
  (∀ a n i,θ (d a n) i=(a:F)^((2:ℕ)*h i)*θ n i) →
  (∀ s n,n∈N₀ s ↔ ∀ i,‖θ n i‖≤‖(π:F)‖^(s:ℤ)) →
  (∀ n,(χ n:ℂ)=ψ (∑ i,if h i=1 then c i*θ n i else 0)) →
  let Ns:=fun s => (N₀ s).map (d (π^(-(s:ℤ)))).toMonoidHom
  (∀ s n,n∈Ns s ↔ ∀ i,‖θ n i‖≤‖(π:F)‖^((1-2*(h i:ℤ))*s)) ∧
  Monotone Ns ∧ (⋃ s,(Ns s:Set N))=Set.univ ∧
  (∀ n,∃ S:ℕ,∀ s≥S,n∈Ns s) ∧
  (∀ s,IsCompact (Ns s:Set N) ∧ IsOpen (Ns s:Set N)) ∧
  ∀ s n,n∈N₀ s → (χ (d (π^(-(s:ℤ))) n):ℂ)=
    ψ ((π:F)^(-2*(s:ℤ))*(∑ i,if h i=1 then c i*θ n i else 0))) ∧
 (∀ (F G:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (r c:ℕ) (h:Fin r → ℤ) (z:Fin r → Bool) (π:Fˣ)
  (γ:OpenPartialHomeomorph (Fin r → F) G) (d:Fˣ →* G)
  (B₀:ℕ → Subgroup G),
  let box:=fun (k:Fin r → ℤ) => {x:Fin r → F | ∀ i,‖x i‖≤‖(π:F)‖^(k i)}
  let off:=fun i => if z i then (c:ℤ) else 0
  ‖(π:F)‖<1 → (∀ i,h i≤0) → γ 0=1 → box (fun _ => 0)⊆γ.source →
  (∀ s:ℕ,(B₀ s:Set G)=γ '' box (fun i => (s:ℤ)+off i)) →
  (∀ (s:ℕ) x,x∈box (fun _ => 0) →
    γ (fun i => (π:F)^(-2*(s:ℤ)*h i)*x i)=
      d (π^(-(s:ℤ)))*γ x*(d (π^(-(s:ℤ))))⁻¹) →
  let Bs:=fun (s:ℕ) => (fun g => d (π^(-(s:ℤ)))*g*(d (π^(-(s:ℤ))))⁻¹) '' (B₀ s:Set G)
  (∀ s,Bs s=γ '' box (fun i => (1-2*h i)*s+off i)) ∧
  Antitone Bs ∧ (∀ s,IsCompact (Bs s) ∧ IsOpen (Bs s)) ∧
  (∀ U:Set G,IsOpen U → 1∈U → ∃ S:ℕ,∀ s≥S,Bs s⊆U) ∧
  ∀ i,z i=true → ∀ s:ℕ,(1-2*h i)*s+off i=(1-2*h i)*s+c) ∧
 (∀ (J V:Type) [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [CompactSpace J] [T2Space J] [MeasurableSpace J] [BorelSpace J]
  [AddCommGroup V] [Module ℂ V] (A B:Subgroup J)
  [CompactSpace A] [CompactSpace B]
  (μ:MeasureTheory.Measure J) (ν:MeasureTheory.Measure A) (η:MeasureTheory.Measure B)
  [μ.IsHaarMeasure] [ν.IsHaarMeasure] [η.IsHaarMeasure]
  [MeasureTheory.IsProbabilityMeasure μ] [MeasureTheory.IsProbabilityMeasure ν]
  [MeasureTheory.IsProbabilityMeasure η]
  (ρ:J →* Module.End ℂ V) (χ:J →* ℂˣ) (e a b:Module.End ℂ V),
  (∀ x:J,∃ u:A,∃ v:B,x=u.val*v.val) →
  (∀ x:B,χ x.val=1) → IsLocallyConstant χ →
  (∀ (l:Module.Dual ℂ V) v,IsLocallyConstant (fun x:J => l (ρ x v))) →
  (∀ (l:Module.Dual ℂ V) v,l (e v)=∫ x,((χ x)⁻¹:ℂˣ).val*l (ρ x v) ∂μ) →
  (∀ (l:Module.Dual ℂ V) v,l (a v)=∫ x:A,((χ x.val)⁻¹:ℂˣ).val*l (ρ x.val v) ∂ν) →
  (∀ (l:Module.Dual ℂ V) v,l (b v)=∫ x:B,l (ρ x.val v) ∂η) →
  e=a*b ∧ e=b*a ∧ e*e=e ∧
  (∀ x:J,ρ x*e=(χ x:ℂ) • e ∧ e*ρ x=(χ x:ℂ) • e)) ∧
 ∀ (G V:Type) [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ:G →* Module.End ℂ V) (B₀ B₁:Subgroup G)
  (e f a b:Module.End ℂ V),
  B₁≤B₀ → f=a*b →
  (∀ x∈B₀,ρ x*e=e) →
  (∀ v,(∀ x∈B₁,ρ x v=v) → b v=v) → f*e=a*e)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F N _ _ _ _ _ r h c π θ d N₀ ψ χ hp hh hd hn hc Ns
    have pos := norm_pos_iff.mpr π.ne_zero
    have anti := zpow_right_anti₀ pos hp.le
    have mem (s : ℕ) (n : N) : n ∈ Ns s ↔
        ∀ i, ‖θ n i‖ ≤ ‖(π:F)‖ ^ ((1-2*(h i:ℤ))*(s:ℤ)) := by
      let D := d (π^(-(s:ℤ)))
      obtain ⟨m, rfl⟩ := D.surjective n
      have eq : D m ∈ Ns s ↔ m ∈ N₀ s := by
        constructor
        · rintro ⟨y, hy, he⟩
          exact D.injective (show D y = D m from he) ▸ hy
        · exact fun hm => ⟨m, hm, rfl⟩
      rw [eq, hn]
      apply forall_congr'
      intro i
      dsimp [D]
      rw [hd, Units.val_zpow_eq_zpow_val, norm_mul, norm_pow, norm_zpow]
      have E : (1-2*(h i:ℤ))*(s:ℤ) = -(s:ℤ)*↑(2*h i)+(s:ℤ) := by
        push_cast
        ring
      rw [E, zpow_add₀ pos.ne', zpow_mul, zpow_natCast (‖(π:F)‖ ^ (-(s:ℤ))) (2*h i),
        mul_le_mul_iff_right₀ (by positivity : 0 < (‖(π:F)‖ ^ (-(s:ℤ))) ^ (2*h i))]
    have mono : Monotone Ns := by
      intro s t st n hn'
      apply (mem t n).2
      intro i
      exact ((mem s n).1 hn' i).trans (anti (mul_le_mul_of_nonpos_left
        (Int.ofNat_le.mpr st) (by have := hh i; omega)))
    have ev (n : N) : ∃ S : ℕ, ∀ s ≥ S, n ∈ Ns s := by
      obtain ⟨S,hS⟩ := pow_unbounded_of_one_lt ‖θ n‖ (one_lt_inv₀ pos |>.mpr hp)
      refine ⟨S, fun s hs => mono hs ((mem S n).2 fun i => ?_)⟩
      apply (norm_le_pi_norm (θ n) i).trans
      apply hS.le.trans
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      apply anti
      have := hh i
      nlinarith [mul_nonneg (show 0 ≤ (h i:ℤ)-1 by omega) (Int.natCast_nonneg S)]
    refine ⟨mem, mono, Set.eq_univ_of_forall ?_, ev, ?_, ?_⟩
    · intro n
      obtain ⟨s,hs⟩ := ev n
      exact Set.mem_iUnion.mpr ⟨s, hs s le_rfl⟩
    · intro s
      let k := fun i => (1-2*(h i:ℤ))*(s:ℤ)
      let Q := {x : Fin r → F | ∀ i, ‖x i‖ ≤ ‖(π:F)‖ ^ k i}
      have eq : (Ns s : Set N) = θ.symm '' Q := by
        ext n
        change n ∈ Ns s ↔ n ∈ θ.toEquiv.symm '' Q
        rw [Equiv.image_symm_eq_preimage]
        exact mem s n
      rw [eq]
      obtain ⟨C,O⟩ := hcBox (F := F) _ pos k
      exact ⟨C.image θ.symm.continuous, θ.symm.isOpenMap _ O⟩
    · intro s n _
      rw [hc, Finset.mul_sum]
      apply congrArg ψ
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : h i = 1
      · simp only [hi, ite_true, hd, Units.val_zpow_eq_zpow_val, mul_one]
        rw [show -2*(s:ℤ) = -(s:ℤ)*(2:ℤ) by ring, zpow_mul]
        norm_num
        <;> ring
      · simp [hi]
  · intro F G _ _ _ _ _ _ r c h z π γ d B₀ box off hp hh hγ src hb hd Bs
    have pos := norm_pos_iff.mpr π.ne_zero
    have anti := zpow_right_anti₀ pos hp.le
    let k := fun (s : ℕ) i => (1-2*h i)*(s:ℤ)+off i
    have ho (i : Fin r) : 0 ≤ off i := by unfold off; split <;> omega
    have low (s : ℕ) (i : Fin r) : (s:ℤ) ≤ k s i := by
      unfold k
      nlinarith [ho i, mul_nonpos_of_nonpos_of_nonneg (hh i) (Int.natCast_nonneg s)]
    have sub (s : ℕ) : box (fun i => (s:ℤ)+off i) ⊆ box (fun _ => 0) :=
      fun _ hx i => (hx i).trans (anti (add_nonneg (Int.natCast_nonneg _) (ho i)))
    have eq (s : ℕ) : Bs s = γ '' box (k s) := by
      let t := fun i => -2*(s:ℤ)*h i
      let D := fun x : Fin r → F => fun i => (π:F)^t i*x i
      have iffD (x : Fin r → F) : D x ∈ box (k s) ↔ x ∈ box (fun i => (s:ℤ)+off i) := by
        apply forall_congr'
        intro i
        change ‖(π:F)^t i*x i‖ ≤ ‖(π:F)‖ ^ k s i ↔ _
        rw [norm_mul, norm_zpow, show k s i = t i + ((s:ℤ)+off i) by unfold k t; ring,
          zpow_add₀ pos.ne', mul_le_mul_iff_right₀ (zpow_pos pos _)]
      unfold Bs
      rw [hb]
      apply Set.Subset.antisymm
      · rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
        exact ⟨D x, (iffD x).2 hx, hd s x (sub s hx)⟩
      · rintro _ ⟨y,hy,rfl⟩
        let x := fun i => ((π:F)^t i)⁻¹*y i
        have E : D x = y := by
          funext i
          exact mul_inv_cancel_left₀ (zpow_ne_zero _ π.ne_zero) _
        have hx := (iffD x).1 (by rw [E]; exact hy)
        refine ⟨γ x, ⟨x,hx,rfl⟩, ?_⟩
        exact (hd s x (sub s hx)).symm.trans (congrArg γ E)
    refine ⟨eq, ?_, ?_, ?_, fun i hi s => by simp [off, hi]⟩
    · intro s t st
      rw [eq, eq]
      apply Set.image_mono
      intro x hx i
      exact (hx i).trans (anti (add_le_add
        (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr st) (by have := hh i; omega)) le_rfl))
    · intro s
      rw [eq]
      have incl : box (k s) ⊆ γ.source :=
        fun x hx => src (show x ∈ box (fun _ => 0) from fun i =>
          (hx i).trans (anti ((Int.natCast_nonneg s).trans (low s i))))
      obtain ⟨C,O⟩ := hcBox (F := F) _ pos (k s)
      exact ⟨C.image_of_continuousOn (γ.continuousOn.mono incl),
        γ.isOpen_image_of_subset_source O incl⟩
    · intro U hU hu
      have zero : (0 : Fin r → F) ∈ γ.source := src (by simp [box])
      have H : γ ⁻¹' U ∈ 𝓝 (0 : Fin r → F) := γ.continuousAt zero (hU.mem_nhds (show γ 0 ∈ U by rwa [hγ]))
      obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp H
      obtain ⟨S,hS⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one pos.le hp).eventually
        (gt_mem_nhds he)).exists
      refine ⟨S, fun s hs => ?_⟩
      rw [eq]
      rintro _ ⟨x,hx,rfl⟩
      change x ∈ γ ⁻¹' U
      apply hball
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ?_ (show ‖(π:F)‖ ^ S < ε from hS)
      apply (pi_norm_le_iff_of_nonneg (pow_nonneg pos.le S)).2
      intro i
      rw [← zpow_natCast]
      exact (hx i).trans (anti ((Int.ofNat_le.mpr hs).trans (low s i)))
  · intro J V _ _ _ _ _ _ _ _ _ A B _ _ μ ν η _ _ _ _ _ _ ρ χ e a b fac trivχ lc coeff he ha hb
    let T := fun x : J => ((χ x)⁻¹ : ℂˣ).val • ρ x
    have tm (x y : J) : T (x*y) = T x * T y := by
      unfold T
      rw [map_mul, map_mul, mul_inv, Units.val_mul, smul_mul_assoc,
        mul_smul_comm, smul_smul]
    have ct (l : Module.Dual ℂ V) (v : V) : Continuous fun x => l (T x v) := by
      simp only [T, LinearMap.smul_apply, map_smul, smul_eq_mul]
      exact (lc.comp (fun u : ℂˣ => (u⁻¹).val)).continuous.mul (coeff l v).continuous
    have E := hcAvg μ T e tm ct (by
      intro l v
      simpa only [T, LinearMap.smul_apply, map_smul, smul_eq_mul] using he l v)
    have A' := hcAvg ν (fun x : A => T x.val) a
      (fun x y => tm x.val y.val) (fun l v => (ct l v).comp continuous_subtype_val)
      (by
        intro l v
        simpa only [T, LinearMap.smul_apply, map_smul, smul_eq_mul] using ha l v)
    have B' := hcAvg η (fun x : B => T x.val) b
      (fun x y => tm x.val y.val) (fun l v => (ct l v).comp continuous_subtype_val)
      (by
        intro l v
        simp only [T, trivχ, inv_one, Units.val_one, one_smul]
        exact hb l v)
    have ae : a * e = e := by
      simpa using A'.2 1 e (fun x => by simp [(E.1 x.val).1])
    have be : b * e = e := by
      simpa using B'.2 1 e (fun x => by simp [(E.1 x.val).1])
    have ea : e * a = e := by
      simpa using A'.2 e 1 (fun x => by simp [(E.1 x.val).2])
    have eb : e * b = e := by
      simpa using B'.2 e 1 (fun x => by simp [(E.1 x.val).2])
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← E.2 a b, ae, eb]
      intro x
      obtain ⟨u,v,rfl⟩ := fac x
      rw [tm, ← mul_assoc, (A'.1 u).2, mul_assoc, (B'.1 v).1]
    · rw [← E.2 b a, be, ea]
      intro x
      obtain ⟨u,v,hu⟩ := fac x⁻¹
      have hx : x = (v⁻¹ : B).val * (u⁻¹ : A).val := by
        simpa using congrArg Inv.inv hu
      rw [hx, tm, ← mul_assoc, (B'.1 v⁻¹).2, mul_assoc, (A'.1 u⁻¹).1]
    · simpa using E.2 e 1 (fun x => by simp [(E.1 x).2])
    · intro x
      have cancel : (χ x : ℂ) • T x = ρ x := by
        unfold T
        rw [smul_smul,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      constructor
      · rw [← cancel, smul_mul_assoc, (E.1 x).1]
      · rw [← cancel, mul_smul_comm, (E.1 x).2]
  · intro G V _ _ _ ρ B₀ B₁ e f a b sub hf fixed hb
    have be : b * e = e := by
      apply LinearMap.ext
      intro v
      change b (e v) = e v
      apply hb (e v)
      intro x hx
      exact DFunLike.congr_fun (fixed x (sub hx)) v
    rw [hf, mul_assoc, be]
