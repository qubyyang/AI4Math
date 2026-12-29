import Mathlib

open Filter Topology Polynomial

theorem Conjectures.EdgePublic.HcEllipticSupportAndRegularDiscriminant : (by
  classical
  exact ((∀ (J : Type) [Finite J] (d : ℕ) (j : ℕ → J) (a : ℕ → Fin d → ℕ),
      (∀ n, n ≤ Finset.univ.sup (a n)) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, j (s n) = j (s 0)) ∧
      ∃ B : Finset (Fin d), B.Nonempty ∧
        (∀ i ∈ B, Filter.Tendsto (fun n => a (s n) i) Filter.atTop Filter.atTop) ∧
        ∀ i ∉ B, ∀ n, a (s n) i = a (s 0) i) ∧
    (∀ (F G : Type) [Field F] [Group G] (m : ℕ) (b : Fin m → ℕ)
      (z : G) (M : Set G) (N : ((i : Fin m) → Fin (b i) → F) → G)
      (A : ∀ i : Fin m, (Fin (b i) → F) ≃ₗ[F] (Fin (b i) → F))
      (R : ∀ i : Fin m, ((j : Fin m) → Fin (b j) → F) → Fin (b i) → F),
      (∀ i x y, (∀ j, j < i → x j = y j) → R i x = R i y) →
      (∀ x, ((N x)⁻¹*z*N x ∈ M ↔ ∀ i, A i (x i) = R i x)) →
      ∃! x, (N x)⁻¹*z*N x ∈ M) ∧
    (∀ (G J : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [FirstCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      [Finite J] (d : ℕ) (x : G) (K D V : Set G) (j : G → J) (k : G → G)
      (a : G → Fin d → ℕ) (C W : ℕ → Set G) (P M : J → Finset (Fin d) → Set G),
      IsCompact K → (∀ h, k h ∈ K) → IsOpen V → x ∈ V → Monotone C → (∀ n, MeasurableSet (C n)) →
      (∃ b : ℕ, ∀ h, h ∈ C (b*(1+Finset.univ.sup (a h)))) →
      (∀ U : Set G, IsOpen U → 1 ∈ U → ∃ N, ∀ n ≥ N, W n ⊆ U) →
      (∀ j (B : Finset (Fin d)), B.Nonempty → IsClosed (P j B)) →
      (∀ j (B : Finset (Fin d)), B.Nonempty → ∀ g, g⁻¹*x*g ∉ M j B) →
      (∀ j (B : Finset (Fin d)), B.Nonempty → ∀ g, g⁻¹*x*g ∈ P j B →
        ∃ u, u⁻¹*(g⁻¹*x*g)*u ∈ M j B) →
      (∃ c : ℕ, ∀ y ∈ V, ∀ h, h⁻¹*y*h ∈ D → ∀ (B : Finset (Fin d)), B.Nonempty →
        ∀ n : ℕ, (∀ i ∈ B, n+c ≤ a h i) →
        ∃ p ∈ P (j h) B, ∃ u ∈ W n, (k h)⁻¹*y*k h = p*u) →
      ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ ∃ H : ℕ, ∀ y ∈ U,
        (∀ h, h⁻¹*y*h ∈ D → h ∈ C H) ∧
        ∀ (μ : MeasureTheory.Measure G) (f : G → ℂ), Function.support f ⊆ D →
          ∀ n ≥ H, (∫ h in C n, f (h⁻¹*y*h) ∂μ) = ∫ h, f (h⁻¹*y*h) ∂μ) ∧
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (π : Y → X) (Z : Set Y) (A : Set X),
      IsClosedMap π → IsClosed Z → Dense A → A ⊆ π '' Z → ∀ x, ∃ y ∈ Z, π y = x) ∧
    (∀ (F : Type) [Field F] (m r : ℕ) (a : Fin m → F),
      let D := fun x : (Fin r → F) × (Fin m → F) => (x.1, fun i => (1-a i)*x.2 i)
      (Function.Surjective D ↔ ∀ i, a i ≠ 1)) ∧
    (∀ (F : Type) [Field F] (n r m : ℕ) (A : Matrix (Fin n) (Fin n) F)
      (e : Fin n ≃ Fin r ⊕ Fin m) (a : Fin m → F),
      (∀ i j, j < i → A i j = 0) →
      (∀ i, A i i = Sum.elim (fun _ => (1:F)) a (e i)) →
      let Δ := (A.charpoly.comp (Polynomial.X+1)).coeff r
      let T := Matrix.diagonal (Sum.elim (fun _ : Fin r => (1:F)) a)
      Δ = ∏ i, (1-a i) ∧
      (Δ ≠ 0 ↔ ∀ i, a i ≠ 1) ∧
      (Δ ≠ 0 ↔ ∀ w, (T.mulVec w = w ↔ ∀ i, w (.inr i) = 0))) ∧
    (∀ (G F : Type) [Group G] [Field F] (T : Subgroup G) (m : ℕ)
      (root : G → Fin m → F) (δ : G → F) (x t : G),
      t ∈ T → (∀ g y, δ (g⁻¹*y*g) = δ y) →
      (∀ y ∈ T, δ y = ∏ i, (1-root y i)) →
      δ x = ∏ i, (1-root t i) →
      ((∀ i, root t i ≠ 1) → ∃ u, u⁻¹*x*u = t) →
      (δ x ≠ 0 ↔ ∃ g, g⁻¹*x*g ∈ T ∧ ∀ i, root (g⁻¹*x*g) i ≠ 1)) ∧
    ∀ (G F A : Type) [Group G] [Field F] [CommRing A] [Algebra F A]
      [Algebra A F] [IsScalarTower F A F] [Algebra.FinitePresentation F A]
      (T Z : Subgroup G) (dim : Set G → ℕ) (r : ℕ),
      let tangent := Module.finrank F (Derivation F A F)
      T ≤ Z → dim T = r → r ≤ dim Z → dim Z ≤ tangent →
      (Algebra.Smooth F A ↔ dim Z = tangent) → (T < Z → dim T < dim Z) →
      (Derivation F A F ≃ₗ[F] (Fin r → F)) →
      tangent = r ∧ Algebra.Smooth F A ∧ Z = T)) := by
  classical
  have constantSub (J : Type) [Finite J] (j : ℕ → J) :
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, j (s n) = j (s 0) := by
    have h : ∃ᶠ n in atTop, ∃ v, j n = v :=
      (Eventually.of_forall fun n => ⟨j n, rfl⟩).frequently
    obtain ⟨v,hv⟩ := frequently_exists.mp h
    obtain ⟨s,hs,he⟩ := extraction_of_frequently_atTop hv
    exact ⟨s,hs,fun n => (he n).trans (he 0).symm⟩
  have nz (F : Type) [Field F] (m : ℕ) (a : Fin m → F) :
      (∏ i, (1-a i)) ≠ 0 ↔ ∀ i, a i ≠ 1 := by
    simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, sub_ne_zero]
    exact forall_congr' fun i => ne_comm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro J _ d j a ha
    have aux (S : Finset (Fin d)) :
        ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, j (s n) = j (s 0)) ∧
          ∀ i ∈ S, Tendsto (fun n => a (s n) i) atTop atTop ∨
            ∀ n, a (s n) i = a (s 0) i := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨s,h,e⟩ := constantSub J j
        exact ⟨s,h,e,by simp⟩
      | @insert i S _ ih =>
        obtain ⟨s,h,e,q⟩ := ih
        by_cases t : Tendsto (fun n => a (s n) i) atTop atTop
        · exact ⟨s,h,e,by
            intro l hl
            rcases Finset.mem_insert.mp hl with rfl | hl
            · exact Or.inl t
            exact q l hl⟩
        rw [tendsto_atTop] at t
        obtain ⟨b,ht⟩ := not_forall.mp t
        have hb : ∃ᶠ n in atTop, a (s n) i < b := by
          simpa only [not_le] using (not_eventually.mp ht)
        have f : ∃ᶠ n in atTop, ∃ v : Fin b, a (s n) i = v.val := by
          apply hb.mono
          intro n hn
          exact ⟨⟨a (s n) i,hn⟩,rfl⟩
        obtain ⟨v,hv⟩ := frequently_exists.mp f
        obtain ⟨u,hu,eu⟩ := extraction_of_frequently_atTop hv
        refine ⟨s ∘ u,h.comp hu,fun n => (e _).trans (e _).symm,?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact Or.inr fun n => (eu n).trans (eu 0).symm
        rcases q l hl with hq | hq
        · exact Or.inl (hq.comp hu.tendsto_atTop)
        exact Or.inr fun n => (hq _).trans (hq _).symm
    obtain ⟨s,h,e,q⟩ := aux Finset.univ
    let B := Finset.univ.filter fun i => Tendsto (fun n => a (s n) i) atTop atTop
    have hc : ∀ i ∉ B, ∀ n, a (s n) i = a (s 0) i := by
      intro i hi
      exact (q i (Finset.mem_univ _)).resolve_left fun t =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
    refine ⟨s,h,e,B,?_,fun i hi => (Finset.mem_filter.mp hi).2,hc⟩
    by_contra hn
    let n := Finset.univ.sup (a (s 0)) + 1
    have eq : a (s n) = a (s 0) := funext fun i => hc i (fun hi => hn ⟨i,hi⟩) n
    have le := (h.id_le n).trans (ha (s n))
    rw [eq] at le
    exact Nat.not_succ_le_self _ le
  · intro F G _ _ m b z M N A R hr he
    let L := fun (x : (i : Fin m) → Fin (b i) → F) (i : Fin m) => (A i).symm (R i x)
    have aux (n : ℕ) : ∃ x : (i : Fin m) → Fin (b i) → F, ∀ i : Fin m, i.val < n → A i (x i) = R i x := by
      induction n with
      | zero => exact ⟨0,by simp⟩
      | succ n ih =>
        obtain ⟨x,h⟩ := ih
        refine ⟨L x,?_⟩
        intro i hi
        dsimp only [L]
        rw [LinearEquiv.apply_symm_apply]
        apply hr
        intro j hj
        apply (A j).injective
        rw [LinearEquiv.apply_symm_apply,h j (by omega)]
    obtain ⟨x,h⟩ := aux m
    refine ⟨x,(he x).mpr fun i => h i i.isLt,?_⟩
    intro y hy
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply (A i).injective
      rw [(he y).mp hy i,h i i.isLt,hr i y x ih]
  · intro G J _ _ _ _ _ _ _ _ d x K D V j k a C W P M hK hk ho hx hm hme hb hw hp hM hu hc
    obtain ⟨b,hb⟩ := hb
    obtain ⟨c,hc⟩ := hc
    let good := fun z : G × ℕ => ∀ h, h⁻¹*z.1*h ∈ D → h ∈ C (b*(1+(z.2+c)))
    have ev : ∀ᶠ z in 𝓝 x ×ˢ (atTop : Filter ℕ), good z := by
      by_contra bad
      have fr : ∃ᶠ z in 𝓝 x ×ˢ (atTop : Filter ℕ), ¬ good z := by
        exact not_eventually.mp bad
      obtain ⟨z,hz,hf⟩ := frequently_iff_seq_frequently.mp fr
      have ty := tendsto_fst.comp hz
      have tn := tendsto_snd.comp hz
      have ff : ∃ᶠ l in atTop, ∃ v : J × Fin d, ∃ u ∈ W (z l).2,
          ∃ g ∈ K, g⁻¹*(z l).1*g*u⁻¹ ∈ P v.1 {v.2} := by
        apply (hf.and_eventually (ty.eventually (ho.mem_nhds hx))).mono
        rintro l ⟨hbad,hV⟩
        unfold good at hbad
        push Not at hbad
        obtain ⟨h,hd,hout⟩ := hbad
        have big : ¬ Finset.univ.sup (a h) ≤ (z l).2+c :=
          fun le => hout (hm (Nat.mul_le_mul_left b (Nat.add_le_add_left le 1)) (hb h))
        rw [Finset.sup_le_iff] at big
        push Not at big
        obtain ⟨i,_,hi⟩ := big
        obtain ⟨p,hp',u,hw',eq⟩ := hc (z l).1 hV h hd {i} (Finset.singleton_nonempty _) (z l).2
          (by simpa using hi.le)
        exact ⟨(j h,i),u,hw',k h,hk h,by rw [eq,mul_inv_cancel_right]; exact hp'⟩
      obtain ⟨v,hv⟩ := frequently_exists.mp ff
      obtain ⟨s,hs,hs'⟩ := extraction_of_frequently_atTop hv
      choose u hwu g hg hpg using hs'
      obtain ⟨q,_,r,hr,tr⟩ := hK.tendsto_subseq hg
      have tu : Tendsto u atTop (𝓝 1) := by
        rw [tendsto_def]
        intro S hS
        obtain ⟨U,subU,hU,h1⟩ := mem_nhds_iff.mp hS
        obtain ⟨N,hN⟩ := hw U hU h1
        filter_upwards [(tn.comp hs.tendsto_atTop).eventually (eventually_ge_atTop N)] with l hl
        exact subU (hN _ hl (hwu l))
      have t := ((tr.inv.mul (ty.comp (hs.comp hr).tendsto_atTop)).mul tr).mul
        (tu.comp hr.tendsto_atTop).inv
      have mem := (hp v.1 {v.2} (Finset.singleton_nonempty _)).mem_of_tendsto t
        (Eventually.of_forall fun l => hpg (r l))
      simp only [inv_one,mul_one] at mem
      obtain ⟨w,hw'⟩ := hu v.1 {v.2} (Finset.singleton_nonempty _) q mem
      apply hM v.1 {v.2} (Finset.singleton_nonempty _) (q*w)
      simpa only [mul_inv_rev,mul_assoc] using hw'
    obtain ⟨S,hS,L,hL,sub⟩ := mem_prod_iff.mp ev
    obtain ⟨U,hU,ou,xu⟩ := mem_nhds_iff.mp hS
    obtain ⟨l,hl⟩ := Filter.nonempty_of_mem hL
    refine ⟨U,ou,xu,b*(1+(l+c)),?_⟩
    intro y hy
    have bound : good (y,l) := sub (show (y,l) ∈ S ×ˢ L from ⟨hU hy,hl⟩)
    refine ⟨bound,?_⟩
    intro μ f hf n hn
    rw [← MeasureTheory.integral_indicator (hme n)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with h
    by_cases hh : h ∈ C n
    · exact Set.indicator_of_mem hh _
    rw [Set.indicator_of_notMem hh]
    exact Eq.symm (of_not_not fun ne => hh (hm hn (bound h (hf ne))))
  · intro X Y _ _ π Z A hc hz hd hs x
    exact closure_minimal hs (hc Z hz) (hd x)
  · intro F _ m r a D
    constructor
    · intro h i hi
      obtain ⟨x,hx⟩ := h (0,fun _ => 1)
      have e := congrArg (fun p : (Fin r → F) × (Fin m → F) => p.2 i) hx
      simp [D,hi] at e
    intro h y
    refine ⟨(y.1,fun i => y.2 i / (1-a i)),Prod.ext rfl ?_⟩
    funext i
    exact mul_div_cancel₀ _ (sub_ne_zero.mpr (h i).symm)
  · intro F _ n r m A e a ht hd Δ T
    have tri : A.charmatrix.IsUpperTriangular := by
      intro i j hij
      change j < i at hij
      rw [Matrix.charmatrix_apply_ne _ _ _ hij.ne',ht i j hij,map_zero,neg_zero]
    have eq : Δ = ∏ i, (1-a i) := by
      unfold Δ Matrix.charpoly
      rw [Matrix.det_of_isUpperTriangular tri,Polynomial.prod_comp]
      simp only [Matrix.charmatrix_apply_eq,hd,sub_comp,X_comp,C_comp]
      rw [Equiv.prod_comp e (fun i => (X+1 : F[X]) - C (Sum.elim (fun _ : Fin r => (1:F)) a i)),
        Fintype.prod_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,map_one,add_sub_cancel_right,
        Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [show (X ^ r * ∏ i, (X+1-C (a i))).coeff r =
          (∏ i, (X+1-C (a i))).coeff 0 from by
            simpa using coeff_X_pow_mul (∏ i, (X+1-C (a i))) r 0]
      rw [coeff_zero_eq_eval_zero,eval_prod]
      simp 
    refine ⟨eq,by rw [eq,nz],?_⟩
    rw [eq,nz]
    constructor
    · intro h w
      constructor
      · intro hw i
        have he := congrFun hw (.inr i)
        simp only [T,Matrix.mulVec_diagonal,Sum.elim_inr] at he
        exact (mul_eq_zero.mp (show (a i - 1)*w (.inr i) = 0 by
          rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr (h i))
      intro hw
      funext i
      cases i <;> simp [T,Matrix.mulVec_diagonal,hw]
    intro h i hi
    let w : Fin r ⊕ Fin m → F := fun j => if j = .inr i then 1 else 0
    have hw : T.mulVec w = w := by
      funext j
      by_cases hj : j = .inr i
      · subst j
        simp [T,Matrix.mulVec_diagonal,hi]
      simp [T,Matrix.mulVec_diagonal,w,hj]
    simpa [w] using (h w).mp hw i
  · intro G F _ _ T m root δ x t ht inv prod eq conj
    constructor
    · intro h
      rw [eq,nz] at h
      obtain ⟨g,hg⟩ := conj h
      exact ⟨g,by rw [hg]; exact ht,by rw [hg]; exact h⟩
    rintro ⟨g,hg,h⟩
    rw [← inv g x,prod _ hg,nz]
    exact h
  · intro G F A _ _ _ _ _ _ _ T Z dim r tangent h ht hl hu hs hg e
    have eq : tangent = r := by simpa [tangent] using e.finrank_eq
    refine ⟨eq,hs.mpr (by omega),?_⟩
    exact (h.eq_or_lt.resolve_right fun lt => by have := hg lt; omega).symm
