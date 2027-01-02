import Conjectures.LanglandsBridges.V4GeometricNormalPSubgroups

open MvPolynomial

theorem Conjectures.LanglandsBridges.V4GlobalReductiveHopfPresentation : (by
  classical
  exact
    ∀ (p:ℕ) [Fact p.Prime] (F:Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let B:=AlgebraicClosure F
    let M:=fun (R:Type) (s:ℕ)=>Matrix (Fin s) (Fin s) R
    let Z:=fun s:ℕ=>Bool × Fin s × Fin s
    let coord:=fun {R:Type} {s:ℕ} (a b:M R s) (i:Z s) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let pt:=fun {s:ℕ} (x:(M B s)ˣ)=>coord x.val x.inv
    ∀ (A : Type) [CommRing A] [HopfAlgebra F A],
      let P := WithConv (A →ₐ[F] B)
      let ev := fun (x : Pˣ) {n : ℕ} (c : Fin n → B) (a : Fin n → A) =>
        ∑ i, c i * x.val.ofConv (a i)
      let closed := fun (N : Subgroup Pˣ) =>
        ∀ y : Pˣ, (∀ (n : ℕ) (c : Fin n → B) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0) → ev y c a = 0) → y ∈ N
      let connected := fun (N : Subgroup Pˣ) =>
        ∀ (n : ℕ) (c : Fin n → B) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0 ∨ ev x c a = 1) →
          (∀ x ∈ N, ev x c a = 0) ∨ (∀ x ∈ N, ev x c a = 1)
      let unipotent := fun (N : Subgroup Pˣ) =>
        ∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar B ^ r) = 1
      Algebra.Smooth F A →
      (∀ e : TensorProduct F B A, e * e = e → e = 0 ∨ e = 1) →
      (∀ N : Subgroup Pˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) →
      ∃ (m:ℕ) (U:(M A m)ˣ) (H:Subgroup (M B m)ˣ) (e:Pˣ ≃* ↥H),
    let gen:=(MvPolynomial.aeval (coord U.val U.inv) : MvPolynomial (Z m) F →ₐ[F] A)
    0 < m ∧ Function.Surjective gen ∧
    (∀ (C:Type) [CommRing C] [Algebra F C],
      let act:=fun x:WithConv (A →ₐ[F] C)=>Matrix.of fun i j=>x.ofConv (U.val i j)
      act 1=1 ∧ ∀ x y,act (x*y)=act x * act y) ∧
    (∀ x i,pt (e x).val i=x.val.ofConv (coord U.val U.inv i)) ∧
    (∀ f,gen f=0 ↔ ∀ x∈H,MvPolynomial.eval₂ (algebraMap F B) (pt x) f=0) ∧
    let van:=fun f:MvPolynomial (Z m) B=>∀ x∈H,MvPolynomial.eval (pt x) f=0
    (∀ x:(M B m)ˣ,(∀ f,van f→MvPolynomial.eval (pt x) f=0)→x∈H) ∧
    (∀ f g,van (f*g)→van f∨van g) ∧
    (∀ N:Subgroup H,N.Normal→(∀ x∈N,(x.val.val-1)^m=0)→N=⊥) ∧
    (∀ f,van f→f∈Ideal.span {q | van q ∧ ∃ a:MvPolynomial (Z m) F,
      MvPolynomial.map (algebraMap F B) a=q})) := by
  classical
  intro p hp F _ _ _ B M Z coord pt A _ _ P ev closed connected unipotent hsm hc hrad
  letI : Algebra.Smooth F A := hsm
  let T := TensorProduct F B A
  letI : IsDomain T := NPHypFib.domain_fibre F A B hc
  let j : A →ₐ[F] T := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F B).injective
  letI : IsDomain A := Function.Injective.isDomain j hj
  let u := fun x : Pˣ => x.val.ofConv
  have hu : Function.Surjective u := by
    intro a
    obtain ⟨x, hx⟩ := HopfD.unitP B (WithConv.toConv a)
    exact ⟨x, congrArg WithConv.ofConv hx⟩
  have detect (a : A) (ha : ∀ x : Pˣ, u x a = 0) : a = 0 := by
    apply hj
    rw [map_zero]
    apply IsNilpotent.eq_zero
    apply LiuWeyl.WC.nil_of_points B
    intro g
    obtain ⟨x, rfl⟩ := NPHypFib.eval_surjective u hu g
    change 1 * u x a = 0
    rw [one_mul, ha]
  obtain ⟨m, U, hm, hg, hlaw⟩ := HopfD.findU (R := F) (A := A)
  obtain ⟨H, e, he, hH⟩ := HopfD.imageU (k := B) U hlaw hg
  let v := HopfD.pt U
  let J := HopfD.rel F v
  let s := MvPolynomial.map (σ := Z m) (algebraMap F B)
  let I := J.map s
  letI : I.IsPrime := HopfD.fibPrime v hg B
  let Q := MvPolynomial (Z m) B ⧸ I
  let q : MvPolynomial (Z m) B →ₐ[B] Q := Ideal.Quotient.mkₐ B I
  let van := fun f : MvPolynomial (Z m) B => ∀ x ∈ H, MvPolynomial.eval (pt x) f = 0
  have hvan (f : MvPolynomial (Z m) B) : van f ↔ f ∈ I := by
    constructor
    · intro hf
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q f = 0
      apply IsNilpotent.eq_zero
      apply LiuWeyl.WC.nil_of_points B
      intro g
      let w := fun i : Z m => g (q (X i))
      have hcomp : g.comp q = aeval w := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [AlgHom.comp_apply, aeval_X]
      have eval_eq (r : MvPolynomial (Z m) B) : eval w r = g (q r) :=
        (DFunLike.congr_fun hcomp r).symm
      obtain ⟨a, ha⟩ := (HopfD.literal v hg w).mpr (fun r hr => by
        rw [eval_eq, show q r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero])
      obtain ⟨x, hx⟩ := hu a
      have hw : pt (e x).val = w := funext fun i =>
        (he x i).trans ((DFunLike.congr_fun hx (v i)).trans (ha i))
      rw [← eval_eq, ← hw]
      exact hf (e x).val (e x).property
    · intro hf x hx
      exact (hH x).mp hx f hf
  letI : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  letI : CharP F p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  letI : CharP B p := charP_of_injective_algebraMap (algebraMap F B).injective p
  have hpB : Nat.Prime (ringChar B) := (ringChar.eq B p).symm ▸ hp.out
  have hnormal : ∀ N : Subgroup Pˣ, N.Normal → unipotent N → N = ⊥ :=
    NPHypFib.noNormalHopfNP
      (NPHypFib.matrixClaimNP_of_simpleFixNP B (NPHypFib.simple_fix_np B)) hrad
  refine ⟨m, U, H, e, hm, hg, hlaw, he, ?_, ?_, ?_,
    HopfD.noNormal hm hpB H e hnormal, ?_⟩
  · intro f
    have hx (x : Pˣ) :
        eval₂ (algebraMap F B) (pt (e x).val) f = u x (aeval v f) := by
      rw [show pt (e x).val = u x ∘ v from funext (he x), ← aeval_def]
      exact HopfD.compAe v (u x) f
    change aeval v f = 0 ↔ _
    constructor
    · intro hf y hy
      obtain ⟨x, hx'⟩ := e.surjective ⟨y, hy⟩
      have hy' : (e x).val = y := congrArg Subtype.val hx'
      rw [← hy', hx, hf, map_zero]
    · intro hf
      apply detect
      intro x
      rw [← hx]
      exact hf (e x).val (e x).property
  · intro x hx
    exact (hH x).mpr fun f hf => hx f ((hvan f).mpr hf)
  · intro f g hfg
    rcases (show I.IsPrime from inferInstance).mem_or_mem ((hvan (f * g)).mp hfg) with hf | hg'
    · exact Or.inl ((hvan f).mpr hf)
    · exact Or.inr ((hvan g).mpr hg')
  · intro f hf
    have hmem := (hvan f).mp hf
    change f ∈ Ideal.map s J at hmem
    rw [← Ideal.span_eq J, Ideal.map_span] at hmem
    apply Ideal.span_mono _ hmem
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨(hvan (s a)).mpr (Ideal.mem_map_of_mem s ha), a, rfl⟩
