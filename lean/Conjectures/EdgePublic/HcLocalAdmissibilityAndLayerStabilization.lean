import Mathlib

private theorem centralSum {H E : Type} [Group H] [Fintype H] [AddCommGroup E]
    [Module ℂ E] (r : Representation ℂ H E) (f : H → ℂ)
    (hf : ∀ g u, f (g*u*g⁻¹) = f u) (g : H) :
    (∑ u, f u • r u) * r g = r g * (∑ u, f u • r u) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro u
  change r g * (f u • r u) = (f (g*u*g⁻¹) • r (g*u*g⁻¹)) * r g
  rw [hf, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]

theorem Conjectures.EdgePublic.HcLocalAdmissibilityAndLayerStabilization : (by
  classical
  exact ((∀ (G D:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (K:Set G) (U:G → Subgroup G) (good:Set (Subgroup G))
      (test:Subgroup G → D → G → ℂ) (fix:D → Set G → Prop),
      let cap:=fun (V A:Subgroup G) (h:G) => {g:G | g∈V ∧ h⁻¹*g*h∈A}
      IsCompact K → good.Nonempty →
      (∀ A∈good, ∀ B∈good, ∃ V∈good, V≤A ∧ V≤B) →
      (∀ d A B, A⊆B → fix d B → fix d A) →
      (∀ x, U x∈good ∧ IsOpen (U x:Set G) ∧
        ∀ V∈good, V≤U x → ∀ d y, x⁻¹*y∈U x → test V d y≠0 →
        ∃ h, fix d (cap V (U x) h)) →
      ∃ A∈good, ∀ V∈good, V≤A → ∀ d, ∀ y∈K, test V d y≠0 →
        ∃ h, fix d (cap V A h)) ∧
    (∀ (G E:Type) [Group G] [AddCommGroup E] [Module ℂ E]
      (V J:Subgroup G) (ρ:Representation ℂ G E) (b:E) (S:Finset G),
      J≤V → (∀ g∈V, ∀ u∈J, g⁻¹*u*g∈J) →
      (∀ g∈V, ∃ t∈S, t⁻¹*g∈J) → (∀ u∈J, ρ u b=b) →
      let L:=Submodule.span ℂ {w:E | ∃ g∈V, w=ρ g b}
      FiniteDimensional ℂ L ∧ ∀ w∈L, ∀ u∈J, ρ u w=w) ∧
    (∀ (H E I:Type) [Group H] [Fintype H] [Fintype I]
      [AddCommGroup E] [Module ℂ E] (r:Representation ℂ H E)
      (χ:I → H → ℂ) (d:I → ℕ) (b:E),
      let P:=fun i => ∑ u:H, ((d i:ℂ)*χ i u⁻¹/(Fintype.card H:ℂ)) • r u
      (∀ u:H, (∑ i, (d i:ℂ)*χ i u)=(Set.indicator {1} (fun _ => (Fintype.card H:ℂ))) u) →
      (∀ i u v, χ i (u*v*u⁻¹)=χ i v) →
      (∑ i, P i b)=b ∧ (∀ i g, P i*r g=r g*P i)) ∧
    (∀ (H E D:Type) [Group H] [Fintype H] [AddCommGroup E] [Module ℂ E]
      [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
      (r:Representation ℂ H E) (σ:Representation ℂ H D) (J K:Subgroup H) (b:E),
      let Q:=∑ u:H, (((Module.finrank ℂ D:ℂ)/(Fintype.card H:ℂ))*
        LinearMap.trace ℂ D (σ u⁻¹)) • r u
      σ.IsIrreducible → Q b≠0 →
      (∀ u∈J, ∀ w:E, r u w=w) →
      (∃ v:D, v≠0 ∧ ∀ u∈K, σ u v=v) →
      ∃ T:D →ₗ[ℂ] E, Function.Injective T ∧
        (∀ g v, T (σ g v)=r g (T v)) ∧
        (∀ v, Q (T v)=T v) ∧
        ∃ w∈LinearMap.range T, w≠0 ∧ (∀ u∈J, r u w=w) ∧ ∀ u∈K, r u w=w) ∧
    (∀ (G I E:Type) [Group G] [MeasurableSpace G] [Fintype I]
      [AddCommGroup E] [Module ℂ E] (μ:MeasureTheory.Measure G)
      (g:G) (K:Set G) (U V J:Subgroup G) (ρ:Representation ℂ G E)
      (P:I → Module.End ℂ E) (b:E) (W:E →ₗ[ℂ] ℂ)
      (D:I → Submodule ℂ E) (a:G → ℂ) (test:I → G → ℂ),
      b=∑ i, P i b → W b≠0 →
      (∀ i, W (P i b)=(∫ z in K, a z*test i (z*g) ∂μ)) →
      (∀ i, P i b≠0 → ∃ T:E →ₗ[ℂ] E, (∀ v∈D i, v≠0 → T v≠0) ∧
        (∀ v∈D i, ∀ h∈V, T (ρ h v)=ρ h (T v)) ∧
        ∀ v∈D i, ∀ h∈J, ρ h (T v)=T v) →
      (∀ i, ∀ z∈K, test i (z*g)≠0 → ∃ h:G, ∃ v∈D i, v≠0 ∧
        ∀ u∈V, h⁻¹*u*h∈U → ρ u v=v) →
      ∃ i, P i b≠0 ∧ (∃ z∈K, test i (z*g)≠0) ∧
        ∃ h:G, ∃ v:E, v≠0 ∧ (∀ u∈J, ρ u v=v) ∧
          ∀ u∈V, h⁻¹*u*h∈U → ρ u v=v) ∧
    (∀ (r d:ℕ) (β:Fin r → Fin d → ℤ),
      let eval:=fun (x:Fin d → ℚ) i => ∑ j, (β i j:ℚ)*x j
      let dot:=fun (z:Fin d → ℤ) i => ∑ j, β i j*z j
      ∃ S:Finset (Fin d → ℤ), ∃ c:ℕ, 0<c ∧
        (∀ z∈S, ∀ i, |dot z i|<(c:ℤ)) ∧
        ((c=1) ∨ ∃ z∈S, ∃ i, |dot z i|+1=(c:ℤ)) ∧
        ∀ x:Fin d → ℚ, ∃ z∈S, ((∀ i, eval x i=0) → z=0) ∧
        (∀ i, (dot z i<0 ↔ eval x i<0) ∧ (dot z i=0 ↔ eval x i=0)) ∧
        ∀ (u:ℚ) (k:ℕ) (i:Fin r), (k:ℚ)-1<u+dot z i →
          (dot z i<0 → (k:ℚ)<u) ∧
          (0≤dot z i → (k:ℚ)-c<u ∧ (k:ℚ)-c<u+eval x i)) ∧
    (∀ (G E:Type) [Group G] [AddCommGroup E] [Module ℂ E]
      (ρ:Representation ℂ G E) (J V U L:Subgroup G) (h:G)
      (p:Module.End ℂ E) (w:E),
      (∀ u∈J, ρ u w=w) → (∀ u∈V, h⁻¹*u*h∈U → ρ u w=w) →
      (∀ a∈L, ∃ i∈J, ∃ j∈V, h⁻¹*j*h∈U ∧ a=i*j) →
      (∀ v:E, (∀ a∈L, ρ a v=v) → p v=v) → p w=0 → w=0) ∧
    ∀ (X B I:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
      (C:Set X) (φ:B → X → ℂ) (T:ℕ → B → ℂ) (W:B → ℂ)
      (S:ℕ → ℕ → Finset I) (v:ℕ → I → X → ℂ) (K:ℕ),
      ∀ (G E:Type) [Group G] [AddCommGroup E] [Module ℂ E]
        (ρ:Representation ℂ G E) (U:Subgroup G)
        (V J:ℕ → I → Subgroup G) (L:ℕ → I → G → Subgroup G)
        (p:ℕ → I → G → Module.End ℂ E),
      (∀ k≥K, ∀ i, ∀ x∈C, v k i x≠0 → ∃ h:G, ∃ w:E, w≠0 ∧
        (∀ a∈J k i, ρ a w=w) ∧ (∀ a∈V k i, h⁻¹*a*h∈U → ρ a w=w) ∧ p k i h w=0) →
      (∀ k≥K, ∀ i h, ∀ a∈L k i h, ∃ y∈J k i, ∃ z∈V k i, h⁻¹*z*h∈U ∧ a=y*z) →
      (∀ k≥K, ∀ i h w, (∀ a∈L k i h, ρ a w=w) → p k i h w=w) →
      (∀ b, Function.support (φ b) ⊆ C → ∃ d, ∀ k≥d, T k b=W b) →
      (∀ k≥K, ∀ b, ∃ h, ∀ n≥h,
        T (k+1) b-T k b=∫ x, φ b x*(∑ i∈S k n, v k i x) ∂μ) →
      (∀ k≥K, ∀ i, ∀ x∈C, v k i x=0) ∧
      ∀ k≥K, ∀ b, Function.support (φ b) ⊆ C →
        T (k+1) b-T k b=0 ∧ T k b=W b)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G D _ _ _ K U good test fix cap hc hn hd hm hx
    let O := fun x : G => {y : G | x⁻¹*y ∈ U x}
    obtain ⟨s, hs⟩ := hc.elim_finite_subcover O
      (fun x => (hx x).2.1.preimage (continuous_const.mul continuous_id))
      (fun y _ => Set.mem_iUnion.mpr ⟨y, show y⁻¹*y ∈ U y by simp⟩)
    have lower (t : Finset G) : ∃ A ∈ good, ∀ x ∈ t, A ≤ U x := by
      induction t using Finset.induction_on with
      | empty => exact ⟨hn.choose, hn.choose_spec, by simp⟩
      | @insert x t _ ih =>
        obtain ⟨B,hB,h⟩ := ih
        obtain ⟨A,hA,h1,h2⟩ := hd B hB _ (hx x).1
        exact ⟨A,hA,by simpa using And.intro h2 (show ∀ y ∈ t, A ≤ U y from
          fun y hy => h1.trans (h y hy))⟩
    obtain ⟨A,hA,ha⟩ := lower s
    refine ⟨A,hA,?_⟩
    intro V hv hvA d y hy ht
    obtain ⟨x,hx'⟩ := Set.mem_iUnion.mp (hs hy)
    obtain ⟨hxs,hyx⟩ := Set.mem_iUnion.mp hx'
    obtain ⟨h,hh⟩ := (hx x).2.2 V hv (hvA.trans (ha x hxs)) d y hyx ht
    exact ⟨h,hm d (cap V A h) (cap V (U x) h) (fun _ hz => ⟨hz.1,ha x hxs hz.2⟩) hh⟩
  · intro G E _ _ _ V J ρ b S _ hn hs hb L
    constructor
    · apply FiniteDimensional.span_of_finite
      apply ((S.finite_toSet).image (fun t => ρ t b)).subset
      rintro _ ⟨g,hg,rfl⟩
      obtain ⟨t,ht,hj⟩ := hs g hg
      refine ⟨t,ht,?_⟩
      change ρ t b = ρ g b
      calc
        _ = ρ t (ρ (t⁻¹*g) b) := by rw [hb _ hj]
        _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    · intro w hw u hu
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨g,hg,rfl⟩ := hw
        rw [← Module.End.mul_apply, ← map_mul, show u*g = g*(g⁻¹*u*g) by group,
          map_mul, Module.End.mul_apply, hb _ (hn g hg u hu)]
      | zero => simp
      | add _ _ _ _ h k => rw [map_add,h,k]
      | smul _ _ _ h => rw [map_smul,h]
  · intro H E I _ _ _ _ _ r χ d b P hχ hc
    constructor
    · simp only [P, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Finset.sum_div, hχ]
      rw [Finset.sum_eq_single (1 : H)]
      · have hn : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
        simp [hn]
      · intro u _ hu
        simp [Set.indicator,hu]
      · simp
    · intro i g
      apply centralSum r (fun u => (d i : ℂ)*χ i u⁻¹/(Fintype.card H : ℂ))
      intro a u
      rw [show (a*u*a⁻¹)⁻¹ = a*u⁻¹*a⁻¹ by group, hc]
  · intro H E D _ _ _ _ _ _ _ r σ J K b Q hir hq hj hk
    obtain ⟨v,hv,hk⟩ := hk
    letI : Nontrivial D := ⟨v,0,hv⟩
    letI : σ.IsIrreducible := hir
    let n := Module.finrank ℂ D
    let m := Fintype.card H
    let f := fun u : H => ((n : ℂ)/(m : ℂ))*σ.character u⁻¹
    let A : Module.End ℂ D := ∑ u, f u • σ u
    have ha : A = 1 := by
      let F : Representation.IntertwiningMap σ σ :=
        ⟨A, fun g => centralSum σ f (by
          intro a u
          unfold f
          rw [show (a*u*a⁻¹)⁻¹ = a*u⁻¹*a⁻¹ by group, σ.char_conj]) g⟩
      obtain ⟨c,hc⟩ :=
        Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
          (ρ := σ) |>.2 F
      have he : A = c • (1 : Module.End ℂ D) := by
        exact congrArg (fun t : Representation.IntertwiningMap σ σ => t.toLinearMap) hc.symm
      letI : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (by
        rw [Nat.card_eq_fintype_card]
        exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      have ho := Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ σ
      rw [Representation.IsIrreducible.finrank_intertwiningMap_self, Nat.card_eq_fintype_card,
        Nat.cast_one] at ho
      have tr : LinearMap.trace ℂ D A = (n : ℂ) := by
        simp only [A, map_sum, map_smul, smul_eq_mul]
        calc
          _ = (n : ℂ) * ((m : ℂ)⁻¹ * ∑ u, σ.character u * σ.character u⁻¹) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro u _
            change ((n : ℂ)/m * σ.character u⁻¹) * σ.character u = _
            ring
          _ = _ := by rw [show (m : ℂ)⁻¹ * ∑ u, σ.character u * σ.character u⁻¹ = 1 from ho,
            mul_one]
      rw [he,map_smul,LinearMap.trace_one,smul_eq_mul] at tr
      have hn : (Module.finrank ℂ D : ℂ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := ℂ) (M := D)).ne'
      have hc1 : c = 1 := mul_right_cancel₀ hn (tr.trans (one_mul _).symm)
      rw [he,hc1,one_smul]
    let B := Module.finBasis ℂ D
    let T := fun i : Fin n => ∑ u : H,
      ((B.coord i).comp (σ u⁻¹)).smulRight (r u b)
    have ht (i : Fin n) (x : D) :
        T i x = ∑ u : H, B.repr (σ u⁻¹ x) i • r u b := by
      simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply]
      all_goals rfl
    have hex : ∃ i : Fin n, T i (B i) ≠ 0 := by
      by_contra! hz
      apply hq
      calc
        Q b = ((n : ℂ)/m) • ∑ i : Fin n, T i (B i) := by
          simp only [Q, LinearMap.sum_apply, LinearMap.smul_apply, ht]
          conv_rhs => rw [Finset.sum_comm, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro u _
          rw [← Finset.sum_smul, smul_smul, LinearMap.trace_eq_matrix_trace ℂ B]
          simp [Matrix.trace,LinearMap.toMatrix_apply,n,m, Matrix.diag_apply]
        _ = 0 := by simp [hz]
    obtain ⟨i,hi⟩ := hex
    have equiv (g : H) (x : D) : T i (σ g x) = r g (T i x) := by
      rw [ht,ht,map_sum]
      symm
      apply Fintype.sum_equiv (Equiv.mulLeft g)
      intro u
      change r g _ = B.repr (σ (g*u)⁻¹ (σ g x)) i • r (g*u) b
      rw [map_smul, ← Module.End.mul_apply (σ (g*u)⁻¹) (σ g), ← map_mul,
        show (g*u)⁻¹*g = u⁻¹ by group, map_mul, Module.End.mul_apply]
    let F : Representation.IntertwiningMap σ r :=
      ⟨T i, fun g => LinearMap.ext (equiv g)⟩
    have hinj : Function.Injective (T i) := by
      change Function.Injective F
      apply (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
      intro h
      exact hi (congrArg (fun t : Representation.IntertwiningMap σ r => t.toLinearMap (B i)) h)
    refine ⟨T i,hinj,equiv,?_,T i v,⟨v,rfl⟩,fun h => hv (hinj (h.trans (map_zero _).symm)),
      fun u hu => hj u hu _,fun u hu => by rw [← equiv,hk u hu]⟩
    intro x
    calc
      Q (T i x) = T i (A x) := by
        simp only [Q,A,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,equiv]
        all_goals rfl
      _ = _ := by rw [ha,Module.End.one_apply]
  · intro G I E _ _ _ _ _ μ g K U V J ρ P b W D a test hb hw hint ht hs
    have hex : ∃ i, W (P i b) ≠ 0 := by
      by_contra! hz
      apply hw
      calc
        W b = W (∑ i, P i b) := congrArg W hb
        _ = 0 := by simp [map_sum,hz]
    obtain ⟨i,hi⟩ := hex
    have hp : P i b ≠ 0 := fun h => hi (by rw [h,map_zero])
    have hz : ∃ z ∈ K, test i (z*g) ≠ 0 := by
      by_contra! hn
      apply hi
      rw [hint]
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro z h
      simp [hn z h]
    obtain ⟨z,hz,hne⟩ := hz
    obtain ⟨h,v,hv,h0,hfix⟩ := hs i z hz hne
    obtain ⟨T,ht0,hte,htj⟩ := ht i hp
    refine ⟨i,hp,⟨z,hz,hne⟩,h,T v,ht0 v hv h0,htj v hv,?_⟩
    intro u hu hu'
    rw [← hte v hv u hu,hfix u hu hu']
  · intro r d β eval dot
    let pat := fun x : Fin d → ℚ => fun i : Fin r =>
      (decide (eval x i < 0), decide (eval x i = 0))
    have clearDen (x : Fin d → ℚ) : ∃ z : Fin d → ℤ, ∀ i,
        (dot z i < 0 ↔ eval x i < 0) ∧ (dot z i = 0 ↔ eval x i = 0) := by
      let N := ∏ j, (x j).den
      have hp : 0 < N := Finset.prod_pos fun j _ => (x j).den_pos
      have hd (j : Fin d) : (x j).den ∣ N :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      choose q hq using hd
      let z := fun j => (x j).num * (q j : ℤ)
      have hz (j : Fin d) : (z j : ℚ) = (N : ℚ) * x j := by
        have hh : ((x j).num : ℚ) = x j * (x j).den :=
          (div_eq_iff (by exact_mod_cast (x j).den_ne_zero)).mp (x j).num_div_den
        unfold z
        rw [hq j, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hh]
        ring
      refine ⟨z,fun i => ?_⟩
      have he : (dot z i : ℚ) = (N : ℚ) * eval x i := by
        unfold dot eval
        rw [Int.cast_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Int.cast_mul,hz]
        ring
      have hn : (0 : ℚ) < N := by exact_mod_cast hp
      have h1 : (dot z i : ℚ) < 0 ↔ eval x i < 0 := by
        rw [he,mul_neg_iff]
        simp [hn,not_lt.mpr hn.le]
      have h2 : (dot z i : ℚ) = 0 ↔ eval x i = 0 := by
        rw [he,mul_eq_zero]
        simp [hn.ne']
      exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
    choose Z hZ using clearDen
    let R := Set.range pat
    letI : Fintype R := Fintype.ofFinite R
    let rep := fun t : R => t.property.choose
    let S := insert (0 : Fin d → ℤ) (Finset.univ.image (fun t : R => Z (rep t)))
    let A := S ×ˢ (Finset.univ : Finset (Fin r))
    let size := fun t : (Fin d → ℤ) × Fin r => (dot t.1 t.2).natAbs
    let c := A.sup size + 1
    have bound (z) (hz : z ∈ S) (i : Fin r) : |dot z i| < (c : ℤ) := by
      have h : (dot z i).natAbs ≤ A.sup size :=
        Finset.le_sup (f := size) (show (z,i) ∈ A from Finset.mem_product.mpr
          ⟨hz,Finset.mem_univ i⟩)
      unfold c
      rw [← Int.natCast_natAbs]
      omega
    refine ⟨S,c,Nat.succ_pos _,bound,?_,?_⟩
    · by_cases ha : A.Nonempty
      · obtain ⟨⟨z,i⟩,ht,he⟩ := Finset.exists_mem_eq_sup A ha size
        right
        refine ⟨z,(Finset.mem_product.mp ht).1,i,?_⟩
        change A.sup size = (dot z i).natAbs at he
        unfold c
        rw [← Int.natCast_natAbs]
        omega
      · left
        simp [c,Finset.not_nonempty_iff_eq_empty.mp ha]
    · intro x
      have pick : ∃ z ∈ S, ((∀ i, eval x i = 0) → z = 0) ∧
          ∀ i, (dot z i < 0 ↔ eval x i < 0) ∧ (dot z i = 0 ↔ eval x i = 0) := by
        by_cases h : ∀ i, eval x i = 0
        · exact ⟨0,by simp [S],fun _ => rfl,by simp [dot,h]⟩
        let t : R := ⟨pat x,x,rfl⟩
        refine ⟨Z (rep t),Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨t,Finset.mem_univ _,rfl⟩),fun hx => (h hx).elim,?_⟩
        intro i
        have he : pat (rep t) = pat x := t.property.choose_spec
        have hi := congrFun he i
        simp [pat] at hi
        exact ⟨(hZ (rep t) i).1.trans hi.1,(hZ (rep t) i).2.trans hi.2⟩
      obtain ⟨z,hz,h0,hs⟩ := pick
      refine ⟨z,hz,h0,hs,?_⟩
      intro u k i hu
      constructor
      · intro h
        have h1 : (dot z i : ℚ) ≤ -1 := by
          exact_mod_cast (show dot z i ≤ -1 by omega)
        linarith
      · intro h
        have hb := (le_abs_self (dot z i)).trans_lt (bound z hz i)
        have h1 : (dot z i : ℚ) + 1 ≤ c := by
          exact_mod_cast (show dot z i + 1 ≤ (c : ℤ) by omega)
        have h2 : 0 ≤ eval x i := le_of_not_gt fun he => (not_lt.mpr h) ((hs i).1.mpr he)
        constructor <;> linarith
  · intro G E _ _ _ ρ J V U L h p w hj hv hl hp hz
    refine Eq.trans (hp w ?_).symm hz
    intro a ha
    obtain ⟨i,hi,j,hj',hu,rfl⟩ := hl a ha
    rw [map_mul,Module.End.mul_apply,hv j hj' hu,hj i hi]
  · intro X B I _ μ C φ T W S v K G E _ _ _ ρ U V J L p hw hl hp he hd
    have zero (k) (hk : k ≥ K) (i) (x) (hx : x ∈ C) : v k i x = 0 := by
      by_contra hn
      obtain ⟨h,w,hne,hj,hv,hz⟩ := hw k hk i x hx hn
      apply hne
      refine Eq.trans (hp k hk i h w ?_).symm hz
      intro a ha
      obtain ⟨y,hy,z,hz',hu,rfl⟩ := hl k hk i h a ha
      rw [map_mul,Module.End.mul_apply,hv z hz' hu,hj y hy]
    refine ⟨zero,?_⟩
    intro k hk b hb
    have step (m) (hm : m ≥ K) : T (m+1) b - T m b = 0 := by
      obtain ⟨n,hn⟩ := hd m hm b
      rw [hn n le_rfl]
      have hf : (fun x => φ b x * ∑ i ∈ S m n, v m i x) = fun _ => (0 : ℂ) := by
        funext x
        by_cases hx : φ b x = 0
        · simp [hx]
        · have hc : x ∈ C := hb hx
          exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => zero m hm i x hc)
      rw [hf,MeasureTheory.integral_zero]
    refine ⟨step k hk,?_⟩
    obtain ⟨d,hd'⟩ := he b hb
    have same (m : ℕ) (hm : k ≤ m) : T m b = T k b := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => exact (sub_eq_zero.mp (step m (hk.trans hm))).trans ih
    exact (same (max k d) (le_max_left _ _)).symm.trans (hd' _ (le_max_right _ _))
