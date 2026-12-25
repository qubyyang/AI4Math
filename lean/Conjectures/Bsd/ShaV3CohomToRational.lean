import Mathlib
import Conjectures.Bsd.ClosureShaFaithfulV3

/- Degree-one comparison adapted from PatchShaAvToNumberField/M01Cohomology.lean
and openai/math OAI/NumberTheory/ShaCohomology.lean (Apache-2.0).
Copyright 2026 The Formal Conjectures Authors and Edison Xie.
Authors of the Mathlib portions: Edison Xie, David Kurniadi Angdinata.
Modified to compare with the rational affine point representation. -/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3

open CategoryTheory Limits Topology Filter
open IsDedekindDomain NumberField TopRep ContinuousCohomology

private lemma injective_i (C : CochainComplex (TopModuleCat ℤ) ℕ) :
    Function.Injective (C.iCycles 1).hom := by
  let S := C.sc 1
  let e := S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
  change Function.Injective S.iCycles.hom
  have he : e.inv ≫ TopModuleCat.kerι S.g = S.iCycles :=
    S.isoCyclesOfIsLimit_inv_ι (TopModuleCat.isLimitKer S.g)
  rw [← he]
  intro x y h
  have eq : e.inv x = e.inv y := Subtype.ext h
  simpa using congrArg (fun z => e.hom z) eq

private lemma pi_properties (C : CochainComplex (TopModuleCat ℤ) ℕ) :
    Function.Surjective (C.homologyπ 1).hom ∧
    ∀ z, (C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  constructor
  · intro x
    obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom x)
    exact ⟨z, he ((ConcreteCategory.congr_hom h z).trans hz)⟩
  · intro z
    rw [← he.eq_iff, map_zero]
    change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
    rw [h, TopModuleCat.hom_cokerπ]
    exact Submodule.Quotient.mk_eq_zero _

section Crossed

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep ℤ G}

private abbrev cochain (z : cocycles X 1) : C(G, C(G, X)) :=
  (((homogeneousCochains X).iCycles 1).hom z).val

private def evalCocycle (z : cocycles X 1) : C(G, X) := cochain z 1

private lemma translate_cocycle (z : cocycles X 1) (g h : G) :
    X.ρ g (evalCocycle z h) = cochain z g (g * h) := by
  have e := (((homogeneousCochains X).iCycles 1).hom z).property g
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e g) (g * h)
  change X.ρ g (cochain z (g⁻¹ * g) (g⁻¹ * (g * h))) = _ at H
  rw [inv_mul_cancel, inv_mul_cancel_left] at H
  exact H

private lemma diff_cocycle (z : cocycles X 1) (g h : G) :
    cochain z g h = evalCocycle z h - evalCocycle z g := by
  have e := ConcreteCategory.congr_hom ((homogeneousCochains X).iCycles_d 1 2) z
  change ((homogeneousCochains X).d 1 2).hom (((homogeneousCochains X).iCycles 1).hom z) = 0 at e
  rw [Subtype.ext_iff, homogeneousCochains.d_apply X 1] at e
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) h
  exact sub_eq_zero.mp H

private lemma crossed_cocycle (z : cocycles X 1) (g h : G) :
    evalCocycle z (g * h) = evalCocycle z g + X.ρ g (evalCocycle z h) := by
  rw [translate_cocycle, diff_cocycle, add_sub_cancel]

private lemma zero_iff_cocycle (z : cocycles X 1) :
    (π X 1).hom z = 0 ↔ ∃ P : X, ∀ g, evalCocycle z g = X.ρ g P - P := by
  let C := homogeneousCochains X
  change (C.homologyπ 1).hom z = 0 ↔ _
  rw [(pi_properties C).2]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.val 1, fun g => ?_⟩
    have h := DFunLike.ext_iff.mp (a.property g) g
    change X.ρ g (a.val (g⁻¹ * g)) = a.val g at h
    rw [inv_mul_cancel] at h
    have e : (C.iCycles 1).hom ((C.toCycles 0 1).hom a) = (C.d 0 1).hom a :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) a
    change ((C.iCycles 1).hom ((C.toCycles 0 1).hom a)).val 1 g = _
    rw [e, homogeneousCochains.d_apply X 0, h]
    rfl
  · rintro ⟨P, hP⟩
    let f : C(G, X) := evalCocycle z + ContinuousMap.const G P
    have hf (g : G) : f g = X.ρ g P := by
      change evalCocycle z g + P = _
      rw [hP, sub_add_cancel]
    let a : C.X 0 := ⟨f, by
      intro g
      apply ContinuousMap.ext
      intro x
      change X.ρ g (f (g⁻¹ * x)) = f x
      rw [hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
    refine ⟨a, injective_i C ?_⟩
    change (C.toCycles 0 1 ≫ C.iCycles 1).hom a = _
    rw [C.toCycles_i, Subtype.ext_iff, homogeneousCochains.d_apply X 0]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change f h - f g = cochain z g h
    rw [diff_cocycle]
    exact add_sub_add_right_eq_sub _ _ P

private def repCocycle (x : continuousCohomology 1 X) : cocycles X 1 :=
  ((pi_properties (homogeneousCochains X)).1 x).choose

private lemma pi_repCocycle (x : continuousCohomology 1 X) :
    (π X 1).hom (repCocycle x) = x :=
  ((pi_properties (homogeneousCochains X)).1 x).choose_spec

private lemma eq_of_sub_cocycle {x y : continuousCohomology 1 X} (P : X)
    (h : ∀ g, evalCocycle (repCocycle x) g - evalCocycle (repCocycle y) g = X.ρ g P - P) :
    x = y := by
  have hh : (π X 1).hom (repCocycle x - repCocycle y) = 0 := by
    refine (zero_iff_cocycle _).2 ⟨P, fun g => ?_⟩
    unfold evalCocycle cochain
    rw [map_sub]
    exact h g
  rwa [map_sub, pi_repCocycle, pi_repCocycle, sub_eq_zero] at hh

private lemma local_zero_cocycle (x : continuousCohomology 1 X) (φ : H →ₜ* G)
    (hx : (ContinuousCohomology.map φ (𝟙 _) (X := X) 1).hom x = 0) :
    ∃ P : X, ∀ g, evalCocycle (repCocycle x) (φ g) = X.ρ (φ g) P - P := by
  let Y : TopRep ℤ H := TopRep.res φ.toMonoidHom X
  let f : Y ⟶ Y := 𝟙 Y
  let z' : cocycles Y 1 := (cocyclesMap φ f 1 (X := X)).hom (repCocycle x)
  have hz' : (π Y 1).hom z' = 0 := by
    have e := ConcreteCategory.congr_hom (π_map φ f 1 (X := X)) (repCocycle x)
    change (ContinuousCohomology.map φ f 1 (X := X)).hom ((π X 1).hom (repCocycle x)) =
      (π Y 1).hom z' at e
    rw [pi_repCocycle] at e
    exact e.symm.trans hx
  obtain ⟨a, ha⟩ := ((pi_properties (homogeneousCochains Y)).2 z').1 hz'
  refine ⟨a.val 1, fun g => ?_⟩
  have hinv := DFunLike.ext_iff.mp (a.property g) g
  change Y.ρ g (a.val (g⁻¹ * g)) = a.val g at hinv
  rw [inv_mul_cancel] at hinv
  have ed : ((homogeneousCochains Y).iCycles 1).hom z' =
      ((homogeneousCochains Y).d 0 1).hom a := by
    rw [← ha]
    exact ConcreteCategory.congr_hom ((homogeneousCochains Y).toCycles_i 0 1) a
  have ec : ((homogeneousCochains Y).iCycles 1).hom z' =
      ((cochainsMap φ f (X := X)).f 1).hom (((homogeneousCochains X).iCycles 1).hom (repCocycle x)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f (X := X)) 1) _
  have hval :
      (((cochainsMap φ f (X := X)).f 1).hom
        (((homogeneousCochains X).iCycles 1).hom (repCocycle x))).val 1 g =
      (((homogeneousCochains Y).d 0 1).hom a).val 1 g := by
    rw [← ec, ed]
  rw [homogeneousCochains.d_apply Y 0] at hval
  change cochain (repCocycle x) (φ 1) (φ g) = a.val g - a.val 1 at hval
  rw [map_one, ← hinv] at hval
  exact hval

end Crossed

section PlaceCoboundary

variable {K L M : Type} [Field K] [Field L] [Field M]

private def liftRingHom (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

private lemma liftRingHom_base (f : K →+* L) (x : K) :
    liftRingHom f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let _ := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

private lemma liftRingHom_action (f : K →+* L) (g : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    liftRingHom f ((Field.absoluteGaloisGroup.map f g).toAlgHom x) =
      g.toAlgHom (liftRingHom f x) := by
  let _ := f.toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ := i.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

private lemma conjugate_lifts (i j : AlgebraicClosure K →+* AlgebraicClosure M)
    (h : ∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) :
    ∃ τ : Field.absoluteGaloisGroup K, ∀ x, i (τ.toAlgHom x) = j x := by
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) :=
    .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩

private lemma local_coboundary {A : TopRep ℤ (Field.absoluteGaloisGroup K)}
    (x : continuousCohomology 1 A) (f : K →+* L)
    (hx : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (𝟙 _) (X := A) 1).hom x = 0)
    (b : L →+* M) (i : AlgebraicClosure K →+* AlgebraicClosure M)
    (hi : ∀ u : K, i (algebraMap K _ u) = algebraMap M _ (b (f u)))
    (r : Field.absoluteGaloisGroup M → Field.absoluteGaloisGroup K)
    (hr : ∀ g u, i ((r g).toAlgHom u) = g.toAlgHom (i u)) :
    ∃ Q : A, ∀ g, evalCocycle (repCocycle x) (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨P, hP⟩ := local_zero_cocycle x (Field.absoluteGaloisGroup.map f) hx
  obtain ⟨τ, hτ⟩ := conjugate_lifts i ((liftRingHom b).comp (liftRingHom f)) (fun u => by
    rw [RingHom.comp_apply, liftRingHom_base, liftRingHom_base, hi])
  refine ⟨A.ρ τ P - evalCocycle (repCocycle x) τ, fun g => ?_⟩
  let σ := Field.absoluteGaloisGroup.map b g
  let s := Field.absoluteGaloisGroup.map f σ
  have he : r g * τ = τ * s := by
    apply AlgEquiv.ext
    intro u
    apply i.injective
    change i ((r g).toAlgHom (τ.toAlgHom u)) =
      i (τ.toAlgHom ((Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map b g)).toAlgHom u))
    rw [hr, hτ, hτ, RingHom.comp_apply, RingHom.comp_apply, liftRingHom_action, liftRingHom_action]
  have hc := congrArg (evalCocycle (repCocycle x)) he
  rw [crossed_cocycle, crossed_cocycle, show evalCocycle (repCocycle x) s = _ from hP σ,
    map_sub] at hc
  rw [map_sub, ← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp]
  exact (eq_sub_of_add_eq hc).trans (by abel)

end PlaceCoboundary

private def rationalRep (E : WeierstrassCurve.Affine ℚ) :
    TopRep ℤ (Field.absoluteGaloisGroup ℚ) := by
  classical
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure ℚ)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  let act := fun σ : Field.absoluteGaloisGroup ℚ =>
    (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom :
        (E.baseChange (AlgebraicClosure ℚ)).Point →+
        (E.baseChange (AlgebraicClosure ℚ)).Point).toIntLinearMap,
      continuous_of_discreteTopology⟩ :
      (E.baseChange (AlgebraicClosure ℚ)).Point →L[ℤ]
        (E.baseChange (AlgebraicClosure ℚ)).Point)
  let rep : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
    TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
      (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
  exact rep

private def rationalKernel (E : WeierstrassCurve.Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (rationalRep E)) :=
  ContinuousCohomology.tateShafarevich
    (fun v : InfinitePlace ℚ => v.Completion) (rationalRep E) 1 ⊓
  ContinuousCohomology.tateShafarevich
    (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (rationalRep E) 1

private def rationalCycle (E : WeierstrassCurve.Affine ℚ)
    (x : continuousCohomology 1 (rationalRep E)) : Galois.cocycles E ℚ Qbar :=
  letI : DiscreteTopology (rationalRep E) := ⟨rfl⟩
  ⟨fun g => evalCocycle (repCocycle x) g,
    (IsLocallyConstant.iff_continuous (evalCocycle (repCocycle x))).2
      (evalCocycle (repCocycle x)).continuous,
    fun g h => crossed_cocycle (repCocycle x) g h⟩

open scoped Classical

section Classes

variable (E : WeierstrassCurve ℚ) (K Ω : Type) [Field K] [CharZero K]
  [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]

private def cycleClass (z : Galois.cocycles E K Ω) : Galois.H1 E K Ω :=
  QuotientAddGroup.mk' (Galois.coboundary E K Ω).range z

private lemma cycleClass_difference (z w : Galois.cocycles E K Ω)
    (h : cycleClass E K Ω z = cycleClass E K Ω w) :
    ∃ P : Galois.Points E Ω, ∀ g : Gal(Ω/K),
      z.val g - w.val g = Galois.act E g P - P := by
  have hd : z - w ∈ (Galois.coboundary E K Ω).range :=
    (QuotientAddGroup.eq_iff_sub_mem (N := (Galois.coboundary E K Ω).range)
      (x := z) (y := w)).mp h
  obtain ⟨P, hP⟩ := hd
  exact ⟨P, fun g => congrArg (fun a : Galois.cocycles E K Ω => a.val g) hP.symm⟩

private def locallyTrivial (i : Qbar →ₐ[ℚ] Ω) (z : Galois.cocycles E ℚ Qbar) : Prop :=
  Galois.res E K i (cycleClass E ℚ Qbar z) = 0

private lemma locallyTrivial_of_point (i : Qbar →ₐ[ℚ] Ω)
    (z : Galois.cocycles E ℚ Qbar) (P : Galois.Points E Ω)
    (h : ∀ g : Gal(Ω/K), Galois.incl E i (z.val (Galois.resG K i g)) =
      Galois.act E g P - P) :
    locallyTrivial E K Ω i z := by
  have hz : Galois.resZ E K i z ∈ (Galois.coboundary E K Ω).range :=
    ⟨P, Subtype.ext (funext fun g => (h g).symm)⟩
  exact (QuotientAddGroup.eq_zero_iff (N := (Galois.coboundary E K Ω).range)
    (Galois.resZ E K i z)).2 hz

end Classes

private def rationalClass (E : WeierstrassCurve.Affine ℚ)
    (x : continuousCohomology 1 (rationalRep E)) : Galois.H1 E ℚ Qbar :=
  cycleClass E ℚ Qbar (rationalCycle E x)

private lemma rationalClass_injective (E : WeierstrassCurve.Affine ℚ) :
    Function.Injective (rationalClass E) := by
  intro x y h
  obtain ⟨P, hP⟩ := cycleClass_difference E ℚ Qbar (rationalCycle E x) (rationalCycle E y) h
  exact eq_of_sub_cocycle (X := rationalRep E) (x := x) (y := y) P hP

section Restriction

variable {M : Type} [Field M] [CharZero M] (i : Qbar →ₐ[ℚ] AlgebraicClosure M)

private lemma restriction_spec (g : Gal(AlgebraicClosure M/M)) (u : Qbar) :
    i (Galois.resG M i g u) = g (i u) := by
  let := i.toRingHom.toAlgebra
  exact (g.restrictScalars ℚ).restrictNormal_commutes _ u

private lemma inclusion_action (E : WeierstrassCurve ℚ)
    (g : Gal(AlgebraicClosure M/M)) (P : Galois.Points E Qbar) :
    Galois.incl E i (Galois.act E (Galois.resG M i g) P) =
      Galois.act E g (Galois.incl E i P) := by
  cases P
  · rfl
  · exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      ⟨restriction_spec i g _, restriction_spec i g _⟩

private lemma rational_res_zero (E : WeierstrassCurve.Affine ℚ)
    (x : continuousCohomology 1 (rationalRep E))
    {L : Type} [Field L] (f : ℚ →+* L) (b : L →+* M)
    (hx : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map f)
      (𝟙 _) (X := rationalRep E) 1).hom x = 0) :
    locallyTrivial E M (AlgebraicClosure M) i (rationalCycle E x) := by
  let j : AlgebraicClosure ℚ →+* AlgebraicClosure M := i.toRingHom
  let r : Field.absoluteGaloisGroup M → Field.absoluteGaloisGroup ℚ :=
    fun g => Galois.resG M i g
  have hj : ∀ u : ℚ, j (algebraMap ℚ _ u) = algebraMap M _ (b (f u)) := by
    intro u
    exact DFunLike.congr_fun (Subsingleton.elim (j.comp (algebraMap ℚ (AlgebraicClosure ℚ)))
      ((algebraMap M (AlgebraicClosure M)).comp (b.comp f))) u
  obtain ⟨P, hp⟩ := local_coboundary (A := rationalRep E) x f hx b j hj r
    (fun g u => restriction_spec i g u)
  let Q : Galois.Points E Qbar := P
  refine locallyTrivial_of_point E M (AlgebraicClosure M) i (rationalCycle E x)
    (Galois.incl E i Q) ?_
  intro g
  rw [← inclusion_action i E g Q, ← map_sub]
  exact congrArg (Galois.incl E i) (hp g)

end Restriction

private lemma real_trivial (E : WeierstrassCurve.Affine ℚ) (x : rationalKernel E) :
    locallyTrivial E ℝ (AlgebraicClosure ℝ) (Galois.embedding ℝ) (rationalCycle E x.val) := by
  have hx := (mem_tateShafarevich (fun v : InfinitePlace ℚ => v.Completion)
    (rationalRep E) 1 x.val).mp x.property.1 Rat.infinitePlace
  exact rational_res_zero (Galois.embedding ℝ) E x.val
    (algebraMap ℚ Rat.infinitePlace.Completion)
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace) hx

private lemma padic_trivial (E : WeierstrassCurve.Affine ℚ) (x : rationalKernel E)
    (p : Nat.Primes) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    locallyTrivial E (Padic p.val) (AlgebraicClosure (Padic p.val))
      (Galois.embedding (Padic p.val)) (rationalCycle E x.val) := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
  let b : v.adicCompletion ℚ →+* Padic p.val :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toAlgHom.toRingHom
  have hx := (mem_tateShafarevich (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ)
    (rationalRep E) 1 x.val).mp x.property.2 v
  exact rational_res_zero (Galois.embedding (Padic p.val)) E x.val
    (algebraMap ℚ (v.adicCompletion ℚ)) b hx

private def mapsToZero {A B : Type} [AddZero A] [AddZero B] (f : A →+ B) (a : A) : Prop :=
  f a = 0

private lemma rationalClass_mem (E : WeierstrassCurve.Affine ℚ) (x : rationalKernel E) :
    rationalClass E x.val ∈ Sha E := by
  change mapsToZero (Galois.localization E) (rationalClass E x.val)
  unfold mapsToZero
  apply Prod.ext
  · exact real_trivial E x
  · funext p
    exact padic_trivial E x p

end Conjectures.Bsd.ShaFaithfulV3

open Conjectures.Bsd.ShaFaithfulV3
open scoped Classical

theorem Conjectures.Bsd.ShaV3CohomToRational : (Conjectures.Bsd.ShaFaithfulV3.CohomToRationalBridge) := by
  intro h
  change ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [Module.Finite ℤ E.Point],
    Finite (rationalKernel E)
  intro E hE _
  letI : Finite (Sha E) := h E hE
  let toSha : rationalKernel E → Sha E :=
    fun x => ⟨rationalClass E x.val, rationalClass_mem E x⟩
  apply Finite.of_injective toSha
  intro x y hxy
  exact Subtype.ext (rationalClass_injective E (congrArg Subtype.val hxy))

end
