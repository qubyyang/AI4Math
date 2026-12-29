import Mathlib

theorem Conjectures.EdgePublic.HcCentralTranslatesAndAnnularBounds : (by
  classical
  exact (∀ (F K E G : Type) [NontriviallyNormedField F] [NontriviallyNormedField K]
      [NormedAddCommGroup E] [NormedSpace F E] [ProperSpace E] [FiniteDimensional F E] [CompleteSpace F] [NormedAlgebra F K]
      [Group G] [MulAction G E] (Z : Submodule F E) (U : ℤ → Set E)
      (eig : E → Set K) (π : F) (N : Set E) (rat central : E → Prop),
    let V := fun k => {x : E | ∃ z ∈ Z, x-z ∈ U k}
    let A := V 0 \ V (-1)
    0 < ‖π‖ → ‖π‖ < 1 → IsClosed (Z : Set E) →
    Monotone U → (∀ k, IsClopen (U k) ∧ (0:E) ∈ U k) →
    (∀ k x, x ∈ U k ↔ π^k • x ∈ U 0) →
    (∀ x, x ∈ N ↔ ∀ j : ℕ, x ∈ U (-(j:ℤ))) →
    (∀ x, rat x → central x → ∃ z ∈ Z, x-z ∈ N) →
    (∀ g : G, ∀ x z : E, z ∈ Z → g • (x+z)=g • x+z) →
    (∀ g : G, ∀ k x, x ∈ U k ↔ g • x ∈ U k) →
    (∃ C ⊆ U 0, IsCompact C ∧ ∀ x ∈ U 0, ∃ g : G, g • x ∈ C) →
    (∀ C : Set E, IsCompact C → ∃ B : ℝ, ∀ x ∈ C, ∀ t ∈ eig x, ‖t‖ ≤ B) →
    (∀ k, ∃ B : ℝ, ∀ x ∈ U k, ∀ t ∈ eig x, ‖t‖ ≤ B) →
    ∀ (n : ℕ) (weights : Z →ₗ[F] (Fin n → K)), Function.Injective weights →
    (∀ (z : Z) (x : E) i, ∃ a ∈ eig x, ∃ b ∈ eig (x-z.val), weights z i=a-b) →
    (∃ M : ℝ, 0 < M ∧ ∀ z : Z, ‖z.val‖ ≤ M*‖weights z‖) ∧
    (∀ (C : Set E) (k : ℤ), IsCompact C → ∃ T : Set E, IsCompact T ∧
      ∀ l ≤ k, ∀ x ∈ C, ∀ z ∈ Z, x-z ∈ U l → z ∈ T) ∧
    (∀ k, IsClopen (V k)) ∧ IsClopen A ∧
    (∀ x, (∀ j : ℕ, x ∈ V (-(j:ℤ))) ↔ ∃ z ∈ Z, x-z ∈ N) ∧
    (∀ x ∈ A, rat x → ¬central x) ∧
    (∃ C ⊆ A, IsCompact C ∧ ∀ x ∈ A, ∃ g : G, ∃ z ∈ Z, g • x-z ∈ C) ∧
    ∀ (B : E →ₗ[F] E →ₗ[F] F) (ψ : F → ℂ) (D : E → ℝ)
      (I : Type) [Fintype I] (W : I → (E → ℂ) → ℂ) (θ : I → E → ℂ)
      (amp : ℕ → E → ℂ) (q : ℝ) (r : ℕ) (dim : I → ℕ) (perm : ℤ → Equiv.Perm I),
    (∀ z ∈ Z, Continuous (fun y => B z y)) →
    (∀ z ∈ Z, ∀ y, ∀ g : G, B z (g • y)=B z y) →
    (∀ y ∈ N, ∃ a : ℕ → G, Filter.Tendsto (fun j => a j • y) Filter.atTop (nhds 0)) →
    (∀ i f h, (∀ y ∈ N, f y=h y) → W i f=W i h) →
    (∀ i x, D x ≠ 0 → Filter.Tendsto
      (fun j => W i (fun y => amp j y*ψ (B x y))) Filter.atTop (nhds (θ i x))) →
    (∀ x, 0 ≤ D x) → (∀ x ∈ N, D x=0) →
    (∀ z ∈ Z, ∀ x, D (x+z)=D x) →
    (∀ g : G, ∀ x, D (g • x)=D x ∧ ∀ i, θ i (g • x)=θ i x) →
    1 < q → (∀ i, dim i ≤ r) →
    (∀ (j : ℤ) x, D (π^j • x)=q^(-(j:ℝ)*r)*D x ∧
      (D x ≠ 0 → ∀ i, ‖θ i (π^j • x)‖=q^((j:ℝ)*dim i/2)*‖θ (perm j i) x‖)) →
    let localBound := fun x : E => ∃ O : Set E, IsOpen O ∧ x ∈ O ∧
      ∃ C : ℝ, ∀ y ∈ O, D y ≠ 0 → ∀ i, Real.sqrt (D y)*‖θ i y‖ ≤ C
    (∀ x ∈ A, rat x → ¬central x → localBound x) →
    (∀ x ∈ A, ¬rat x → ∃ O : Set E, IsOpen O ∧ x ∈ O ∧
      ∃ (H Y : E → ℝ) (M C : ℝ), ∀ y ∈ O, D y ≠ 0 →
        D y=H y*Y y ∧ 0 ≤ H y ∧ 0 ≤ Y y ∧ Y y ≤ M ∧
        ∀ i, Real.sqrt (H y)*‖θ i y‖ ≤ C) →
    (∀ z ∈ Z, ∀ y ∈ N, B z y=0) ∧
    (∀ z ∈ Z, ∀ x, D x ≠ 0 → ∀ i, θ i (x+z)=θ i x) ∧
    (∃ M : ℝ, ∀ x ∈ A, D x ≠ 0 → ∀ i, Real.sqrt (D x)*‖θ i x‖ ≤ M) ∧
    ∀ C : Set E, IsCompact C → ∃ (b : ℤ) (M : ℝ), ∀ x ∈ C, D x ≠ 0 →
      (∃ j ≥ b, ∃ y ∈ A, x=π^j • y) ∧
      ∀ i, Real.sqrt (D x)*‖θ i x‖ ≤ M)) := by
  classical
  intro F K E G _ _ _ _ _ _ _ _ _ _ Z U eig π N rat central V A
    hp hp1 hZ mono hu scale null hc act inv orbit ec eu n weights inj diff
  have pne := norm_pos_iff.mp hp
  let e := LinearEquiv.ofInjective weights inj
  let L := e.symm.toLinearMap.toContinuousLinearMap
  let M := ‖L‖ + 1
  have hm : 0 < M := by unfold M; positivity
  have bound (z : Z) : ‖z.val‖ ≤ M * ‖weights z‖ := by
    have h : ‖L (e z)‖ ≤ M * ‖e z‖ :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by unfold M; linarith) (norm_nonneg _))
    change ‖e.symm (e z)‖ ≤ M * ‖e z‖ at h
    rw [e.symm_apply_apply] at h
    exact h
  have tight (C : Set E) (k : ℤ) (hC : IsCompact C) :
      ∃ T : Set E, IsCompact T ∧ ∀ l ≤ k, ∀ x ∈ C, ∀ z ∈ Z, x-z ∈ U l → z ∈ T := by
    obtain ⟨a,ha⟩ := ec C hC
    obtain ⟨b,hb⟩ := eu k
    refine ⟨_, isCompact_closedBall (0:E) (M * max 0 (a+b)), ?_⟩
    intro l hl x hx z hz h
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (bound ⟨z,hz⟩).trans
    apply mul_le_mul_of_nonneg_left _ hm.le
    apply (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2
    intro i
    obtain ⟨u,hu',v,hv,eq⟩ := diff ⟨z,hz⟩ x i
    rw [eq]
    exact (norm_sub_le _ _).trans ((add_le_add (ha x hx u hu')
      (hb _ (mono hl h) v hv)).trans (le_max_right _ _))
  have uniform (C : Set E) (hC : IsCompact C) (P : ℕ → E → Prop)
      (up : ∀ i j, i ≤ j → ∀ x, P i x → P j x)
      (loc : ∀ x ∈ C, ∃ i, ∀ᶠ y in nhds x, P i y) :
      ∃ i, ∀ x ∈ C, P i x := by
    apply hC.induction_on (p := fun S => ∃ i, ∀ x ∈ S, P i x)
    · exact ⟨0, by simp⟩
    · rintro s t sub ⟨i,h⟩
      exact ⟨i,fun x hx => h x (sub hx)⟩
    · rintro s t ⟨i,h⟩ ⟨j,g⟩
      exact ⟨max i j,fun x hx => hx.elim (fun a => up _ _ (le_max_left i j) x (h x a))
        (fun a => up _ _ (le_max_right i j) x (g x a))⟩
    · intro x hx
      obtain ⟨i,h⟩ := loc x hx
      exact ⟨{y | P i y}, nhdsWithin_le_nhds h, i, fun _ hy => hy⟩
  have cl (k : ℤ) : IsClopen (V k) := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨T,ht,h⟩ := tight _ k (isCompact_closedBall x 1)
      letI : CompactSpace ↥(T ∩ (Z : Set E)) := isCompact_iff_compactSpace.mp (ht.inter_right hZ)
      let S := {p : E × ↥(T ∩ (Z : Set E)) | p.1 - p.2.val ∈ U k}
      have hs : IsClosed S := (hu k).1.1.preimage
        (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))
      have ho := (isClosedMap_fst_of_compactSpace S hs).isOpen_compl
      have xx : x ∈ (Prod.fst '' S)ᶜ := by
        rintro ⟨⟨y,z⟩,hy,rfl⟩
        exact hx ⟨z.val,z.property.2,hy⟩
      filter_upwards [ho.mem_nhds xx, Metric.closedBall_mem_nhds x zero_lt_one] with y hy hyd
      rintro ⟨z,hz,huz⟩
      exact hy ⟨(y,⟨z,h k le_rfl y hyd z hz huz,hz⟩),huz,rfl⟩
    · rw [isOpen_iff_mem_nhds]
      rintro x ⟨z,hz,h⟩
      have ho : IsOpen {y : E | y-z ∈ U k} := (hu k).1.2.preimage (continuous_id.sub continuous_const)
      filter_upwards [ho.mem_nhds (show x ∈ {y : E | y-z ∈ U k} from h)] with y hy
      exact ⟨z,hz,hy⟩
  have ca : IsClopen A := (cl 0).diff (cl (-1))
  have inter (x : E) : (∀ j : ℕ, x ∈ V (-(j:ℤ))) ↔ ∃ z ∈ Z, x-z ∈ N := by
    constructor
    · intro h
      obtain ⟨T,ht,cap⟩ := tight {x} 0 isCompact_singleton
      by_contra bad
      obtain ⟨j,hj⟩ := uniform _ (ht.inter_right hZ)
        (fun i z => x-z ∉ U (-(i:ℤ)))
        (fun i j hij z hi hj => hi (mono (by omega : -(j:ℤ) ≤ -(i:ℤ)) hj)) (by
          intro z hz
          have hn : ¬∀ j : ℕ, x-z ∈ U (-(j:ℤ)) := fun a => bad ⟨z,hz.2,(null _).2 a⟩
          obtain ⟨j,hj⟩ := not_forall.mp hn
          have ho : IsOpen {w : E | x-w ∉ U (-(j:ℤ))} :=
            (hu _).1.1.isOpen_compl.preimage (continuous_const.sub continuous_id)
          exact ⟨j,ho.mem_nhds (show z ∈ {w : E | x-w ∉ U (-(j:ℤ))} from hj)⟩)
      obtain ⟨z,hz,hh⟩ := h j
      exact hj z ⟨cap (-(j:ℤ)) (by omega) x rfl z hz hh,hz⟩ hh
    · rintro ⟨z,hz,h⟩ j
      exact ⟨z,hz,(null _).1 h j⟩
  have nc (x : E) (hx : x ∈ A) (hr : rat x) (hc' : central x) : False := by
    exact hx.2 (by simpa using (inter x).2 (hc x hr hc') 1)
  obtain ⟨R,_,hr,rep⟩ := orbit
  have cover (x : E) (hx : x ∈ A) : ∃ g : G, ∃ z ∈ Z, g • x-z ∈ R ∩ A := by
    obtain ⟨z,hz,h⟩ := hx.1
    obtain ⟨g,hg⟩ := rep _ h
    have sub (y w : E) (hw : w ∈ Z) : g • (y-w) = g • y-w := by
      simpa [sub_eq_add_neg] using act g y (-w) (Z.neg_mem hw)
    rw [sub x z hz] at hg
    refine ⟨g,z,hz,hg,⟨0,Z.zero_mem,by rw [sub_zero, ← sub x z hz]; exact (inv g _ _).1 h⟩,?_⟩
    rintro ⟨w,hw,hh⟩
    apply hx.2
    refine ⟨z+w,Z.add_mem hz hw,(inv g _ _).2 ?_⟩
    rw [← sub_sub, sub _ w hw, sub _ z hz]
    exact hh
  have compact := hr.inter_right ca.1
  refine ⟨⟨M,hm,bound⟩,tight,cl,ca,inter,nc,⟨R ∩ A,Set.inter_subset_right,compact,cover⟩,?_⟩
  intro B ψ D I _ W θ amp q r dim perm cont bi shrink support lim pos dn dz dg hq hd hom
    localBound good other
  have vanish (z : E) (hz : z ∈ Z) (y : E) (hy : y ∈ N) : B z y = 0 := by
    obtain ⟨a,ha⟩ := shrink y hy
    have h := ((cont z hz).tendsto 0).comp ha
    simp only [Function.comp_def, bi z hz, map_zero] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have trans (z : E) (hz : z ∈ Z) (x : E) (hx : D x ≠ 0) (i : I) :
      θ i (x+z) = θ i x := by
    apply tendsto_nhds_unique (lim i _ (by rwa [dz z hz]))
    apply (lim i x hx).congr'
    filter_upwards with j
    apply support
    intro y hy
    simp [vanish z hz y hy]
  have localA (x : E) (hx : x ∈ A) : localBound x := by
    by_cases h : rat x
    · exact good x hx h (nc x hx h)
    obtain ⟨O,ho,ho',H,Y,m,c,hb⟩ := other x hx h
    refine ⟨O,ho,ho',Real.sqrt m * c,?_⟩
    intro y hy dy i
    obtain ⟨eq,hh,_,le,bd⟩ := hb y hy dy
    rw [eq,Real.sqrt_mul hh,mul_comm (Real.sqrt (H y)),mul_assoc]
    exact mul_le_mul (Real.sqrt_le_sqrt le) (bd i) (by positivity) (by positivity)
  obtain ⟨m,bm⟩ := uniform _ compact
    (fun j y => D y ≠ 0 → ∀ i, Real.sqrt (D y)*‖θ i y‖ ≤ (j:ℝ))
    (fun i j hij y hi dy a => (hi dy a).trans (by exact_mod_cast hij)) (by
      intro x hx
      obtain ⟨O,ho,ox,c,h⟩ := localA x hx.2
      obtain ⟨j,hj⟩ := exists_nat_gt c
      refine ⟨j,?_⟩
      filter_upwards [ho.mem_nhds ox] with y hy
      exact fun dy i => (h y hy dy i).trans hj.le)
  have ann (x : E) (hx : x ∈ A) (dx : D x ≠ 0) (i : I) :
      Real.sqrt (D x)*‖θ i x‖ ≤ (m:ℝ) := by
    obtain ⟨g,z,hz,h⟩ := cover x hx
    have d : D (g • x-z) = D x := by
      rw [sub_eq_add_neg,dz _ (Z.neg_mem hz),(dg g x).1]
    have b := bm _ h (by rwa [d]) i
    rw [d,sub_eq_add_neg,trans _ (Z.neg_mem hz) _ (by rwa [(dg g x).1]),(dg g x).2 i] at b
    exact b
  refine ⟨vanish,trans,⟨m,ann⟩,?_⟩
  intro C hC
  obtain ⟨k,hk⟩ := uniform C hC (fun j y => y ∈ U (j:ℤ))
    (fun i j hij _ h => mono (by exact_mod_cast hij : (i:ℤ) ≤ j) h) (by
      intro x _
      have t : Filter.Tendsto (fun j : ℕ => π^j • x) Filter.atTop (nhds (0:E)) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp1).smul
          (show Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (nhds x) from tendsto_const_nhds)
      obtain ⟨j,hj⟩ := (t.eventually ((hu 0).1.2.mem_nhds (hu 0).2)).exists
      exact ⟨j,(hu _).1.2.mem_nhds ((scale _ x).2 (by simpa using hj))⟩)
  have qp : 0 < q := by linarith
  refine ⟨-(k:ℤ),q ^ ((k:ℝ)*r/2) * (m:ℝ),?_⟩
  intro x hx dx
  have miss : ∃ a : ℕ, x ∉ V ((k:ℤ)-a) := by
    by_contra! h
    obtain ⟨z,hz,hn⟩ := (inter x).1 (fun j => by
      rw [show -(j:ℤ) = (k:ℤ)-↑(k+j) by omega]
      exact h (k+j))
    apply dx
    simpa only [sub_add_cancel] using (dz z hz (x-z)).trans (dn _ hn)
  let a := Nat.find miss
  have ha : x ∉ V ((k:ℤ)-a) := Nat.find_spec miss
  have ap : 0 < a := by
    by_contra! h
    apply ha
    rw [show a = 0 by omega]
    exact ⟨0,Z.zero_mem,by simpa using hk x hx⟩
  let j : ℤ := (a:ℤ)-1-k
  have jl : -(k:ℤ) ≤ j := by unfold j; omega
  have inV : x ∈ V (-j) := by
    rw [show -j = (k:ℤ)-↑(a-1 : ℕ) by unfold j; omega]
    exact not_not.mp (Nat.find_min miss (show a-1 < a by omega))
  have sv (l t : ℤ) (u : E) (h : u ∈ V (l+t)) : π^t • u ∈ V l := by
    obtain ⟨z,hz,hh⟩ := h
    refine ⟨π^t • z,Z.smul_mem _ hz,(scale _ _).2 ?_⟩
    rw [← smul_sub,smul_smul,← zpow_add₀ pne]
    exact (scale _ _).1 hh
  let y := π^(-j) • x
  have eq : x = π^j • y := by
    unfold y
    rw [smul_smul,← zpow_add₀ pne,add_neg_cancel,zpow_zero,one_smul]
  have hy : y ∈ A := by
    refine ⟨sv 0 (-j) x (by simpa using inV),?_⟩
    intro h
    apply ha
    rw [eq]
    apply sv
    rwa [show (k:ℤ)-a+j = -1 by unfold j; omega]
  refine ⟨⟨j,jl,y,hy,eq⟩,?_⟩
  have dy : D y ≠ 0 := by
    intro h
    apply dx
    rw [eq,(hom j y).1,h,mul_zero]
  intro i
  have hj : -(k:ℝ) ≤ (j:ℝ) := by exact_mod_cast jl
  have di : (dim i : ℝ) ≤ r := by exact_mod_cast hd i
  have ex : -(j:ℝ)*r*(1/2) + (j:ℝ)*dim i/2 ≤ (k:ℝ)*r/2 := by
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+k by linarith) (sub_nonneg.mpr di),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) (dim i))]
  rw [eq,(hom j y).1,(hom j y).2 dy i,Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow (q ^ (-(j:ℝ)*r)),← Real.rpow_mul qp.le,
    mul_mul_mul_comm,← Real.rpow_add qp]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hq.le ex)
    (ann y hy dy _) (by positivity) (by positivity)
