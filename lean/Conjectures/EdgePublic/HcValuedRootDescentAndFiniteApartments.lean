import Mathlib

private theorem gridFinite (A : Finset ℝ) (d : ℕ) (hd : 0 < d)
    (s t : ℝ) :
    Set.Finite {r : ℝ | r ∈ Set.Icc s t ∧ ∃ c ∈ A, ∃ k : ℤ, r = c + k / (d : ℝ)} := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  refine (A.finite_toSet.biUnion (fun c _ =>
    (Set.finite_Icc (⌈(s-c)*d⌉ : ℤ) ⌊(t-c)*d⌋).image
      (fun k : ℤ => c + k / (d : ℝ)))).subset ?_
  rintro r ⟨⟨hs, ht⟩, c, hc, k, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨c, hc, k, ⟨Int.ceil_le.mpr
    ((le_div_iff₀ dp).mp (by linarith)), Int.le_floor.mpr
    ((div_le_iff₀ dp).mp (by linarith))⟩, rfl⟩

theorem Conjectures.EdgePublic.HcValuedRootDescentAndFiniteApartments : (by
  classical
  exact ((∀(O:Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
[IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)],
HenselianLocalRing O ∧ PerfectField (IsLocalRing.ResidueField O)) ∧
(∀(G I:Type) [Group G] [Group I]
(B C D L:Type) [MetricSpace B] [MetricSpace C] [MetricSpace D] [MetricSpace L]
[MulAction G B] [MulAction G C] [MulAction G D] [MulAction G L] [MulAction I D]
(X Y Z:Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
[NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
[NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
(b:X → B) (d:Z → D) (l:Y → L)
(i:B → C) (j:C → D) (k:L → D)
(f:X  →ᵃ[ℝ] Z) (h:Y  →ᵃ[ℝ] Z) (nat:X  →ₗ[ℝ] Y)
(Λ:Set X) (t:X → G),
Isometry b → Isometry d → Isometry l → Isometry i → Isometry j → Isometry k →
(∀(g:G) x,i (g•x)=g•i x) →
(∀(g:G) x,j (g•x)=g•j x) →
(∀(g:G) x,k (g•x)=g•k x) →
(∀(g:G) (σ:I) (x:D),σ•(g•x)=g•(σ•x)) →
(∀x,(x∈Set.range k↔∀σ:I,σ•x=x)) →
(∀x,∃(g:G) (y:X),x=g•b y) →
(∀x,j (i (b x))=d (f x)) → (∀y,k (l y)=d (h y)) →
Module.finrank ℝ Y=Module.finrank ℝ Z →
Submodule.span ℝ Λ=⊤ →
(∀u∈Λ,(∀x,t u•b x=b (x-u)) ∧
(∀y,t u•l y=l (y-nat u))) →
Function.Surjective h ∧
∃(e:B → L) (q:X  →ᵃ[ℝ] Y),
Isometry e ∧ Isometry q ∧ q.linear=nat ∧
(∀x,k (e x)=j (i x)) ∧
(∀(g:G) x,e (g•x)=g•e x) ∧
(∀x,e (b x)=l (q x))) ∧
let WTop := WithTop ℝ
∀(G X Y B:Type) [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
[NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [MetricSpace B] [MulAction G B],
let sc := @Subgroup.closure G _
let R := X  →L[ℝ] ℝ
let S := Y  →L[ℝ] ℝ
∀(Φ:Set R) (Ψ:Set S) (l:X  →L[ℝ] Y) (j:Y → B)
(H T D:Subgroup G) (U:R → Subgroup G) (W:S → Subgroup G)
(M:R → Set G) (v:R → G → WTop) (w:S → G → WTop)
(C:Set B) (faces:Set (Set B)) (dim:Set B → ℕ),
let res := fun a:S=> a.comp l
let ry := fun b:R=> {a∈Ψ | ∃t:ℝ,0<t ∧ res a=t•b}
let grp := fun A:Set S=> sc {u | ∃a∈A,u∈W a}
let Z := D⊔grp {a∈Ψ | res a=0}
let pr := fun {E:Type} [Add E] (L:E → Subgroup G)
(p:E → G → WTop) (a:E)=>
{r:ℝ | ∃u∈L a,p a u=r ∧ ∀z∈L (a+a),p a (u*z)≤(r:WTop)}
let Γ := pr U v
let Δ := pr W w
let st := fun m:G=> ∀x,x∈C → m•x∈C
let swap := fun m:G=> fun A B:Subgroup G=>
∀u,(u∈A↔m*u*m⁻¹∈B)
let meet := fun F:Set B=> ∃x,j (l x)∈F
let di := (∀g∈H,st g) ∧
(∀x∈C,∀y∈C,∀z,dist x z+dist z y=dist x y → z∈C) ∧
(∀y,j y∈C↔y∈Set.range l) ∧ j 0∈C ∧
∃F∈faces,meet F ∧ ∀E∈faces,(E ∩ C).Nonempty → F⊆closure E → E=F
let dd := T≤Z ∧ ∀a∈Φ,U a≤grp (ry a) ∧
(a+a∈Φ → ((res '' ry a).ncard≤2)) ∧
∀m∈M a,swap m Z Z ∧ swap m (grp (ry a)) (grp (ry (-a))) ∧
swap m (grp (ry (-a))) (grp (ry a))
let DR := fun {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
(A:Set (E  →L[ℝ] ℝ)) (H T:Subgroup G) (U:(E  →L[ℝ] ℝ) → Subgroup G)
(M:(E  →L[ℝ] ℝ) → Set G)=>
let up := fun x=> sc {g | ∃a∈A,0 < a x ∧ g∈U a}
(∀x,(∀a∈A,a x=0) → x=0) ∧
H=T⊔sc {g | ∃a∈A,g∈U a} ∧
(∀x,(∀a∈A,a x≠0) → ∀t∈T,∀u∈up x,t*u∈up (-x) → t*u=1) ∧
∀a∈A,U a≠⊥ ∧ (a+a∈A → U (a+a) < U a) ∧
(∃m∈H,M a={g | ∃t∈T,g=t*m}) ∧
(∀u∈U (-a),u≠1 → ∃x∈U a,∃y∈U a,x*u*y∈M a) ∧
(∀b∈A,∀u∈U a,∀z∈U b,u*z*u⁻¹*z⁻¹∈sc
{g | ∃p q:ℕ,0<p ∧ 0<q ∧ p•a+q•b∈A ∧ g∈U (p•a+q•b)}) ∧
∃h:E,a h=2 ∧ ∀b∈A,(∃n:ℤ,b h=n) ∧ b-(b h)•a∈A ∧
∀m∈M a,swap m (U b) (U (b-(b h)•a))
let three := fun {E:Type} (Φ:Set E) (U:E → Subgroup G) (v:E → G → WTop)=> ∀a∈Φ,∃u∈U a,∃y∈U a,∃z∈U a,
v a u < v a y ∧ v a y < v a z
let ok := fun {R:Type} [AddCommGroup R] [Module ℝ R] (Φ:Set R)
(U:R → Subgroup G) (M:R → Set G) (v:R → G → WTop)=>
let L := fun (a:R) (r:ℝ)=> {u∈U a | (r:WTop)≤v a u}
∀a∈Φ,
{u∈U a | v a u=⊤}={1} ∧
(∀r,∃N:Subgroup G,(N:Set G)=L a r) ∧
(∀m∈M a,∃c:ℝ,∀u∈U (-a),v a (m*u*m⁻¹)=v (-a) u+c) ∧
(∀b∈Φ,(¬∃t:ℝ,t>0 ∧ b=t•(-a)) →
∀r s,∀u∈L a r,∀z∈L b s,u*z*u⁻¹*z⁻¹∈sc
{g | ∃p q:ℕ,0<p ∧ 0<q ∧ p•a+q•b∈Φ ∧ g∈L (p•a+q•b) (p*r+q*s)}) ∧
(a+a∈Φ → ∀u∈U (a+a),v (a+a) u=v a u+v a u) ∧
∀u∈U a,u≠1 → ∀x∈U (-a),∀y∈U (-a),x*u*y∈M a →
∃t:ℝ,v a u=t ∧ v (-a) x=(-t:ℝ)
let val := ok Φ U M v
let dv := three Φ U v
let L := fun (a:R) (r:ℝ)=> {u∈U a | (r:WTop)≤v a u}
Function.Injective l → Isometry j →
(∀g:G, Isometry (fun z:B => g • z)) →
(∀a∈Ψ,∀u∈W a,∀y,u • j y=j y ↔ ((-a y:ℝ):WTop)≤w a u) →
(∀a∈Φ,∀u∈U a,∀x,u • j (l x)=j (l x) ↔ ((-a x:ℝ):WTop)≤v a u) →
DR Φ H T U M → (∃M',DR Ψ ⊤ D W M' ∧ three Ψ W w ∧ ok Ψ W M' w) →
Φ.Finite → Ψ.Finite → (∀a∈Ψ,a≠0 ∧ -a∈Ψ) → (∀a∈Φ,a≠0 ∧ -a∈Φ ∧ U a≤H) →
(∀a,a∉Φ → U a=⊥) → (∀a,a∉Ψ → W a=⊥) →
(∀a∈Φ,∃b∈Ψ,res b=a) →
(∀b∈Ψ,∃(d:ℕ) (A:Finset ℝ),0<d ∧
(∀r∈Δ b,∃c∈A,∃k:ℤ,r=c+k/(d:ℝ)) ∧ (∀r:ℝ,∃t∈Δ b,r<t)) →
(∀a∈Φ,∀r∈Γ a,∃b∈Ψ,res b=a ∧ r∈Δ b) →
(∀b∈Ψ,res b∈Φ → ∀r∈Δ b,∃u∈U (res b),
(r:WTop)≤v (res b) u ∧ ∀z∈U (res b+res b),v (res b) (u*z)≤(r:WTop)) →
(∀g∈H,st g) →
(∀x∈C,∀y∈C,∀z,dist x z+dist z y=dist x y → z∈C) →
(∀y,j y∈C↔y∈Set.range l) →
(∃F∈faces,meet F ∧ ∀E∈faces,(E ∩ C).Nonempty → dim E≤dim F) →
(∀F∈faces,∀E∈faces,F⊆closure E → F≠E → dim F < dim E) →
(∀a,v a 1=⊤) → (∀a∈Ψ,res a=0 ∨ res a∈Φ) →
(∀a∈Φ,∀t:ℝ,∀u∈U a,(u∈L a t↔
u∈sc {g | ∃b∈Ψ,∃c:ℝ,0<c ∧ res b=c•a ∧
g∈W b ∧ ((c*t:ℝ):WTop)≤w b g})) →
T≤Z → (∀a∈Φ,U a≤grp (ry a) ∧
(a+a∈Φ → res '' ry a⊆{a,a+a}) ∧
∀m∈M a,swap m Z Z ∧ swap m (grp (ry a)) (grp (ry (-a))) ∧
swap m (grp (ry (-a))) (grp (ry a))) →
(dd → di → dv → val) →
(val → ∀a∈Φ,∀r:ℝ,∀u∈U a,v a u=r →
r∈Γ a ∨ a+a∈Φ ∧ 2*r∈Γ (a+a)) →
∀(O:Set X) (x:X),O.Nonempty → Bornology.IsBounded O →
(∀a∈Φ,a x≠0) →
let P := {a∈Φ | 0 < a x ∧ ¬∃b∈Φ,b+b=a}
let pos := sc {g | ∃a∈Φ,0 < a x ∧ g∈U a}
let gen := fun r:R → ℝ=> sc {g | ∃a∈Φ,g∈L a (r a)}
let pair := fun (r:R → ℝ) (a:R)=>
{g:G | ∃u∈L a (r a),∃z∈L (a+a) (r (a+a)),g=u*z}
let qc := fun r:R → ℝ=> ∀a∈Φ,a+a∈Φ → ∀u∈U (a+a),
∀t:ℝ,v (a+a) u=t → 2*r a≤t → r (a+a)≤t
let prod := fun r:R → ℝ=>
(∀a∈Φ,∀g,(g∈gen r⊓U a↔g∈pair r a)) ∧
∀(m:ℕ) (e:Fin m → R),Function.Injective e → Set.range e=P →
Set.BijOn (fun w:Fin m → G=> (List.ofFn w).prod)
   {w | ∀i,w i∈pair r (e i)} (↑(gen r⊓pos):Set G)
(dv → val → ∀r:R → ℝ,r 0=0 → (∀a b,r (a+b)≤r a+r b) → qc r → prod r) →
let f := fun a:R=> sSup ((fun y=> -a y) '' O)
dd ∧ di ∧ dv ∧ val ∧
(∀a∈Φ,(∀r,r∈Γ a↔∃b∈Ψ,res b=a ∧ r∈Δ b) ∧
∀s t,Set.Finite (Γ a ∩ Set.Icc s t) ∧
Set.Finite ({r:ℝ | ∃u∈U a,v a u=r} ∩ Set.Icc s t)) ∧
f 0=0 ∧ (∀a b,f (a+b)≤f a+f b) ∧ (∀a,f (a+a)=2*f a) ∧ qc f ∧ prod f)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro O _ _ _ _ _
    refine ⟨{ is_henselian := ?_ }, inferInstance⟩
    intro p hp a ha hu
    exact HenselianRing.is_henselian p hp a ha
      (hu.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)))
  · intro G I _ _ B C D L _ _ _ _ _ _ _ _ _ X Y Z _ _ _ _ _ _ _ _
      b d l i j k f h nat Λ t ib idm il ii ij ik ei ej ek _ _ cover fb hl rank span tr
    have hi : Function.Injective h := by
      intro y z hy
      apply il.injective
      apply ik.injective
      rw [hl, hl, hy]
    have hs : Function.Surjective h :=
      h.linear_surjective_iff.mp
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp
          (h.linear_injective_iff.mpr hi))
    let E := AffineEquiv.ofBijective (φ := h) ⟨hi, hs⟩
    let q := E.symm.toAffineMap.comp f
    have hq (x : X) : h (q x) = f x := E.apply_symm_apply (f x)
    have base (x : X) : k (l (q x)) = j (i (b x)) := by rw [hl, hq, fb]
    have liftB (x : B) : ∃ y, k y = j (i x) := by
      obtain ⟨g, z, rfl⟩ := cover x
      exact ⟨g • l (q z), by rw [ek, base, ei, ej]⟩
    choose e he using liftB
    have ie : Isometry e := by
      apply isometry_iff_dist_eq.mpr
      intro x y
      rw [← ik.dist_eq, he, he, ij.dist_eq, ii.dist_eq]
    have eqv (g : G) (x : B) : e (g • x) = g • e x := by
      apply ik.injective
      rw [he, ei, ej, ek, he]
    have eb (x : X) : e (b x) = l (q x) := ik.injective ((he _).trans (base x).symm)
    refine ⟨hs, e, q, ie, ?_, ?_, he, eqv, eb⟩
    · apply isometry_iff_dist_eq.mpr
      intro x y
      rw [← il.dist_eq, ← eb, ← eb, ie.dist_eq, ib.dist_eq]
    · apply LinearMap.ext_on span
      intro u hu
      have ht := eqv (t u) (b u)
      rw [(tr u hu).1, sub_self, eb, eb, (tr u hu).2] at ht
      have h0 := il.injective ht
      have hv : q.linear (u - 0) = q u - q 0 := q.linear_apply_vsub u 0
      rw [sub_zero] at hv
      change q.linear u = nat u
      rw [hv, h0, sub_sub_cancel]
  · intro WTop G X Y B _ _ _ _ _ _ _ _ _ sc R S Φ Ψ l j H T D U W M v w C faces dim
      res ry grp Z pr Γ Δ st swap meet di dd DR three ok val dv L
      _ _ _ _ _ _ _ _ finΨ _ _ _ _ roots grids forward back stable convex rangeC
      maximal strict one _ _ tz data descend splitVal O x nonempty bounded _
      P pos gen pair qc prod product f
    have hd : dd := by
      refine ⟨tz, ?_⟩
      intro a ha
      obtain ⟨hu, hcard, hm⟩ := data a ha
      refine ⟨hu, fun h => ?_, hm⟩
      exact (Set.ncard_le_ncard (hcard h) (by simp)).trans
        ((Set.ncard_insert_le a {a+a}).trans (by simp))
    have hi : di := by
      obtain ⟨F, hf, hmeet, hmax⟩ := maximal
      refine ⟨stable, convex, rangeC, (rangeC 0).mpr ⟨0, map_zero l⟩,
        F, hf, hmeet, ?_⟩
      intro E he hn sub
      by_contra ne
      exact (strict F hf E he sub (Ne.symm ne)).not_ge (hmax E he hn)
    have rev (b : S) (hb : b ∈ Ψ) (ha : res b ∈ Φ) (r : ℝ) (hr : r ∈ Δ b) :
        r ∈ Γ (res b) := by
      obtain ⟨u, hu, low, high⟩ := back b hb ha r hr
      have upper := high 1 (Subgroup.one_mem _)
      rw [mul_one] at upper
      exact ⟨u, hu, le_antisymm upper low, high⟩
    have hv : dv := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := roots a ha
      obtain ⟨_, _, _, _, large⟩ := grids b hb
      obtain ⟨r, hr, _⟩ := large 0
      obtain ⟨s, hs, hrs⟩ := large r
      obtain ⟨u, hu, eu, _⟩ := rev b hb ha r hr
      obtain ⟨y, hy, ey, _⟩ := rev b hb ha s hs
      refine ⟨u, hu, y, hy, 1, Subgroup.one_mem _, ?_⟩
      rw [eu, ey, one]
      exact ⟨WithTop.coe_lt_coe.mpr hrs, WithTop.coe_lt_top s⟩
    have hval := descend hd hi hv
    have finiteG (a : R) (ha : a ∈ Φ) (s t : ℝ) :
        (Γ a ∩ Set.Icc s t).Finite := by
      have fd (b : S) (hb : b ∈ Ψ) : (Δ b ∩ Set.Icc s t).Finite := by
        obtain ⟨d, A, hp, hg, _⟩ := grids b hb
        exact (gridFinite A d hp s t).subset fun r hr => ⟨hr.2, hg r hr.1⟩
      refine (finΨ.biUnion fd).subset ?_
      intro r hr
      obtain ⟨b, hb, _, h⟩ := forward a ha r hr.1
      exact Set.mem_iUnion₂.mpr ⟨b, hb, h, hr.2⟩
    refine ⟨hd, hi, hv, hval, ?_, ?_⟩
    · intro a ha
      refine ⟨fun r => ⟨forward a ha r, ?_⟩, ?_⟩
      · rintro ⟨b, hb, rfl, hr⟩
        exact rev b hb ha r hr
      intro s t
      refine ⟨finiteG a ha s t, ?_⟩
      by_cases h : a+a ∈ Φ
      · refine ((finiteG a ha s t).union
          ((finiteG (a+a) h (2*s) (2*t)).image (fun z => z / 2))).subset ?_
        rintro r ⟨⟨u, hu, eu⟩, hs, ht⟩
        rcases splitVal hval a ha r u hu eu with hr | ⟨_, hr⟩
        · exact Or.inl ⟨hr, hs, ht⟩
        · exact Or.inr ⟨2*r, ⟨hr, by constructor <;> linarith⟩, by dsimp; ring⟩
      · refine (finiteG a ha s t).subset ?_
        rintro r ⟨⟨u, hu, eu⟩, hr⟩
        exact ⟨(splitVal hval a ha r u hu eu).resolve_right (fun p => h p.1), hr⟩
    · have upper (a : R) (y : X) (hy : y ∈ O) : -a y ≤ f a := by
        have bd : BddAbove ((fun z => -a z) '' O) :=
          ((-a).lipschitz.isBounded_image bounded).bddAbove
        exact le_csSup bd ⟨y, hy, rfl⟩
      have least (a : R) (c : ℝ) (hc : ∀ y ∈ O, -a y ≤ c) : f a ≤ c := by
        apply csSup_le (nonempty.image (fun y => -a y))
        rintro _ ⟨y, hy, rfl⟩
        exact hc y hy
      have zero : f 0 = 0 := by
        obtain ⟨y, hy⟩ := nonempty
        exact le_antisymm (least 0 0 (by simp)) (by simpa using upper 0 y hy)
      have sub (a b : R) : f (a+b) ≤ f a + f b := by
        apply least
        intro y hy
        rw [ContinuousLinearMap.add_apply, neg_add]
        exact add_le_add (upper a y hy) (upper b y hy)
      have twice (a : R) : f (a+a) = 2*f a := by
        refine le_antisymm (by rw [two_mul]; exact sub a a) ?_
        have hh : f a ≤ f (a+a) / 2 := by
          apply least
          intro y hy
          have h := upper (a+a) y hy
          rw [ContinuousLinearMap.add_apply] at h
          linarith
        linarith
      have good : qc f := by
        intro a _ _ u _ t _ ht
        rw [twice]
        exact ht
      exact ⟨zero, sub, twice, good, product hv hval f zero sub good⟩
