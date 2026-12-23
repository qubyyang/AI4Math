import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Finite

open scoped BigOperators

private abbrev w4Good (R : Type*) [CommRing R] :=
  {p : R × R // IsCoprime p.1 p.2}

private noncomputable def w4UnitsSubtype (R : Type*) [Monoid R] :
    {x : R // IsUnit x} ≃ Rˣ where
  toFun x := x.property.unit
  invFun u := ⟨u, u.isUnit⟩
  left_inv x := Subtype.ext x.property.unit_spec
  right_inv u := Units.ext u.isUnit.unit_spec

private def w4GoodCongr {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    w4Good R ≃ w4Good S :=
  Equiv.subtypeEquiv (Equiv.prodCongr e.toEquiv e.toEquiv) fun p => by
    change IsCoprime p.1 p.2 ↔ IsCoprime (e p.1) (e p.2)
    exact ⟨fun h => h.map e.toRingHom, fun h => by
      simpa using h.map e.symm.toRingHom⟩

private theorem w4IsCoprimePi {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]
    (x y : ∀ i, R i) : IsCoprime x y ↔ ∀ i, IsCoprime (x i) (y i) := by
  classical
  constructor
  · rintro ⟨u, v, h⟩ i
    exact ⟨u i, v i, congrFun h i⟩
  · intro h
    choose u v huv using h
    exact ⟨u, v, funext huv⟩

private def w4GoodPi {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] :
    w4Good (∀ i, R i) ≃ ∀ i, w4Good (R i) where
  toFun p i := ⟨(p.val.1 i, p.val.2 i), (w4IsCoprimePi _ _).mp p.property i⟩
  invFun f := ⟨(fun i => (f i).val.1, fun i => (f i).val.2),
    (w4IsCoprimePi _ _).mpr fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem w4GoodCard {ι R : Type*} [Fintype ι] {S : ι → Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i) :
    Nat.card (w4Good R) = ∏ i, Nat.card (w4Good (S i)) :=
  (Nat.card_congr ((w4GoodCongr e).trans w4GoodPi)).trans Nat.card_pi

private theorem w4UnitCard {ι R : Type*} [Fintype ι] {S : ι → Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i) :
    Nat.card Rˣ = ∏ i, Nat.card (S i)ˣ :=
  (Nat.card_congr ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits).toEquiv).trans
    Nat.card_pi

private theorem w4RingCard {ι R : Type*} [Fintype ι] {S : ι → Type*}
    [CommRing R] [∀ i, CommRing (S i)] (e : R ≃+* ∀ i, S i) :
    Nat.card R = ∏ i, Nat.card (S i) :=
  (Nat.card_congr e.toEquiv).trans Nat.card_pi

private theorem w4PowerFactor (q : ℝ) (hq : q ≠ 0) (n d : ℕ) :
    q ^ (d * (n + 1)) + q ^ (d * n) =
      q ^ (d * (n + 1)) * (1 + (q ^ d)⁻¹) := by
  rw [Nat.mul_succ, pow_add, mul_add, mul_one, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq),
    mul_one]

private theorem w4Combine {ι R : Type*} [Fintype ι] {S : ι → Type*}
    [CommRing R] [∀ i, CommRing (S i)] [Finite R] (e : R ≃+* ∀ i, S i)
    (c : ι → ℝ)
    (hlocal : ∀ i, (Nat.card (w4Good (S i)) : ℝ) =
      (Nat.card (S i)ˣ : ℝ) * ((Nat.card (S i) : ℝ) * c i)) :
    (Nat.card (w4Good R) : ℝ) / (Nat.card Rˣ : ℝ) =
      (Nat.card R : ℝ) * ∏ i, c i := by
  have hu : (Nat.card Rˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply (div_eq_iff hu).mpr
  simp only [w4GoodCard e, w4UnitCard e, w4RingCard e, Nat.cast_prod, hlocal,
    Finset.prod_mul_distrib]
  ac_rfl

open scoped BigOperators

private noncomputable def w4Repr {F : Type*} [Field F] {Q : Polynomial F}
    (hQ : Q.Monic) : (Fin Q.natDegree → F) ≃ AdjoinRoot Q :=
  Finsupp.equivFunOnFinite.symm.trans (AdjoinRoot.powerBasisAux' hQ).repr.symm.toEquiv

private theorem w4Repr_apply {F : Type*} [Field F] {Q : Polynomial F}
    (hQ : Q.Monic) (c : Fin Q.natDegree → F) :
    w4Repr hQ c = AdjoinRoot.mk Q
      (∑ i : Fin Q.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) := by
  change (AdjoinRoot.powerBasisAux' hQ).repr.symm (Finsupp.equivFunOnFinite.symm c) = _
  rw [AdjoinRoot.powerBasisAux'_repr_symm_apply]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Polynomial.C_mul_X_pow_eq_monomial]

private theorem w4Repr_finite {F : Type*} [Field F] [Fintype F] {Q : Polynomial F}
    (hQ : Q.Monic) : Finite (AdjoinRoot Q) := by
  classical
  exact Finite.of_injective (w4Repr hQ).symm (w4Repr hQ).symm.injective

private theorem w4Repr_card {F : Type*} [Field F] [Fintype F] {Q : Polynomial F}
    (hQ : Q.Monic) : Nat.card (AdjoinRoot Q) = Fintype.card F ^ Q.natDegree := by
  classical
  rw [Nat.card_congr (w4Repr hQ).symm, Nat.card_eq_fintype_card]
  exact Fintype.card_pi_const F Q.natDegree

private theorem w4Mk_unit {F : Type*} [Field F] (Q a : Polynomial F) :
    IsUnit (AdjoinRoot.mk Q a) ↔ IsCoprime a Q := by
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := isUnit_iff_exists_inv'.mp ha
    obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective x
    have h : Q ∣ u * a - 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_mul, map_one, hx, sub_self]
    obtain ⟨v, hv⟩ := h
    exact ⟨u, -v, by rw [neg_mul, mul_comm v Q, ← hv, ← sub_eq_add_neg, sub_sub_cancel]⟩
  · rintro ⟨u, v, h⟩
    refine isUnit_iff_exists_inv'.mpr ⟨AdjoinRoot.mk Q u, ?_⟩
    have hh := congrArg (AdjoinRoot.mk Q) h
    have hz : AdjoinRoot.mk Q Q = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
    simpa only [map_add, map_mul, map_one, hz, mul_zero, add_zero] using hh

private theorem w4Mk_pair {F : Type*} [Field F] (Q a b : Polynomial F) :
    IsCoprime (AdjoinRoot.mk Q a) (AdjoinRoot.mk Q b) ↔
      IsCoprime a b ∨ ∃ u v : Polynomial F, Q ∣ (u * a + v * b - 1) := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective y
    exact Or.inr ⟨u, v, by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_add, map_mul, map_mul, map_one, h, sub_self]⟩
  · rintro (h | ⟨u, v, huv⟩)
    · exact h.map (AdjoinRoot.mk Q)
    · refine ⟨AdjoinRoot.mk Q u, AdjoinRoot.mk Q v, ?_⟩
      simpa only [map_sub, map_add, map_mul, map_one, sub_eq_zero] using
        (AdjoinRoot.mk_eq_zero.mpr huv)

private theorem w4FilteredCard {α β : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (q : β → Prop) (e : α ≃ β)
    (h : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = Nat.card {b // q b} := by
  rw [← Fintype.card_subtype p, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.subtypeEquiv h)

private theorem w4Repr_unit_card {F : Type*} [Field F] [Fintype F] {Q : Polynomial F}
    (hQ : Q.Monic) : (by
      classical
      exact let mkV : (Fin Q.natDegree → F) → Polynomial F := fun c =>
              ∑ i : Fin Q.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
            (Finset.univ.filter (fun r => IsCoprime (mkV r) Q)).card =
              Nat.card {r : AdjoinRoot Q // IsUnit r}) := by
  classical
  let mkV : (Fin Q.natDegree → F) → Polynomial F := fun c =>
    ∑ i : Fin Q.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  change (Finset.univ.filter fun r => IsCoprime (mkV r) Q).card = _
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine (w4Repr hQ).subtypeEquiv (fun r => ?_)
  rw [w4Repr_apply, w4Mk_unit]

private theorem w4Repr_pair_card {F : Type*} [Field F] [Fintype F] {Q : Polynomial F}
    (hQ : Q.Monic) : (by
      classical
      exact let mkV : (Fin Q.natDegree → F) → Polynomial F := fun c =>
              ∑ i : Fin Q.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
            let coprimePairs : Finset ((Fin Q.natDegree → F) × (Fin Q.natDegree → F)) :=
              Finset.univ.filter (fun p => IsCoprime (mkV p.1) (mkV p.2) ∨
                ∃ u v : Polynomial F, Q ∣ (u * mkV p.1 + v * mkV p.2 - 1))
            coprimePairs.card =
              Nat.card {p : AdjoinRoot Q × AdjoinRoot Q // IsCoprime p.1 p.2}) := by
  classical
  let mkV : (Fin Q.natDegree → F) → Polynomial F := fun c =>
    ∑ i : Fin Q.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let good (p : (Fin Q.natDegree → F) × (Fin Q.natDegree → F)) :=
    IsCoprime (mkV p.1) (mkV p.2) ∨
      ∃ u v : Polynomial F, Q ∣ (u * mkV p.1 + v * mkV p.2 - 1)
  let goodQ (p : AdjoinRoot Q × AdjoinRoot Q) := IsCoprime p.1 p.2
  let e := (w4Repr hQ).prodCongr (w4Repr hQ)
  have he (p : (Fin Q.natDegree → F) × (Fin Q.natDegree → F)) :
      good p ↔ goodQ (e p) := by
    change good p ↔ IsCoprime (w4Repr hQ p.1) (w4Repr hQ p.2)
    rw [w4Repr_apply, w4Repr_apply]
    exact (w4Mk_pair Q (mkV p.1) (mkV p.2)).symm
  exact w4FilteredCard good goodQ e he

open scoped BigOperators
open UniqueFactorizationMonoid

namespace GammaIndex

variable {F : Type} [Field F] [DecidableEq F]

theorem gammaFactor_monic (Q : Polynomial F) (hQ : Q.Monic)
    (p : (normalizedFactors Q).toFinset) : (p : Polynomial F).Monic :=
  (Polynomial.mem_normalizedFactors_iff hQ.ne_zero |>.mp (Multiset.mem_toFinset.mp p.property)).2.1

theorem gammaFactor_irreducible (Q : Polynomial F)
    (p : (normalizedFactors Q).toFinset) : Irreducible (p : Polynomial F) :=
  irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp p.property)

theorem gammaFactor_count_pos (Q : Polynomial F)
    (p : (normalizedFactors Q).toFinset) : 0 < (normalizedFactors Q).count (p : Polynomial F) :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp p.property)

noncomputable def gammaCrt (Q : Polynomial F) (hQ : Q.Monic) :
    (Polynomial F ⧸ Ideal.span {Q}) ≃+*
      ∀ p : (normalizedFactors Q).toFinset,
        Polynomial F ⧸ Ideal.span {(p : Polynomial F) ^ ((normalizedFactors Q).count (p : Polynomial F) - 1 + 1)} := by
  let f := fun p : (normalizedFactors Q).toFinset =>
    (p : Polynomial F) ^ ((normalizedFactors Q).count (p : Polynomial F) - 1 + 1)
  have hf : ∀ i j : (normalizedFactors Q).toFinset, i ≠ j → IsCoprime (f i) (f j) := by
    intro i j hij
    have h : IsCoprime (i : Polynomial F) (j : Polynomial F) :=
      (gammaFactor_irreducible Q i).coprime_iff_not_dvd.mpr fun hd =>
        hij (Subtype.ext (normalizedFactors_eq_of_dvd Q _ (Multiset.mem_toFinset.mp i.property)
          _ (Multiset.mem_toFinset.mp j.property) hd))
    exact h.pow
  have hprod : (∏ p, f p) = Q := by
    have hpow (p : (normalizedFactors Q).toFinset) :
        (normalizedFactors Q).count (p : Polynomial F) - 1 + 1 =
          (normalizedFactors Q).count (p : Polynomial F) :=
      Nat.sub_add_cancel (gammaFactor_count_pos Q p)
    calc
      (∏ p, f p) = ∏ p : (normalizedFactors Q).toFinset, (p : Polynomial F) ^
          (normalizedFactors Q).count (p : Polynomial F) := by simp only [f, hpow]
      _ = (normalizedFactors Q).prod := by
        exact (Finset.prod_coe_sort _ (fun p : Polynomial F => p ^
          (normalizedFactors Q).count p)).trans (Finset.prod_multiset_count _).symm
      _ = Q := (prod_normalizedFactors_eq hQ.ne_zero).trans hQ.normalize_eq_self
  have hspan : (Ideal.span {Q} : Ideal (Polynomial F)) = ⨅ i, Ideal.span {f i} := by
    rw [Ideal.iInf_span_singleton hf, hprod]
  exact (Ideal.quotEquivOfEq hspan).trans
    (Ideal.quotientInfRingEquivPiQuotient _ fun i j hij =>
      (Ideal.isCoprime_span_singleton_iff (f i) (f j)).mpr (hf i j hij))

end GammaIndex

private theorem w4LocalUnit {F : Type*} [Field F] (p : Polynomial F)
    (hi : Irreducible p) (n : ℕ) (a : Polynomial F) :
    IsUnit (AdjoinRoot.mk (p ^ (n + 1)) a) ↔ ¬ p ∣ a := by
  let I : Ideal (Polynomial F) := Ideal.span {p}
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hi
  have h := Ideal.Quotient.isUnit_mk_pow_iff_notMem I (Nat.succ_ne_zero n) (x := a)
  rw [show I ^ (n + 1) = Ideal.span {p ^ (n + 1)} from
      Ideal.span_singleton_pow p (n + 1), show I = Ideal.span {p} from rfl,
    Ideal.mem_span_singleton] at h
  exact h

private theorem w4LocalCoprime {F : Type*} [Field F] (p : Polynomial F)
    (hi : Irreducible p) (n : ℕ) (x y : AdjoinRoot (p ^ (n + 1))) :
    IsCoprime x y ↔ IsUnit x ∨ IsUnit y := by
  constructor
  · contrapose!
    intro h
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective y
    have ha : p ∣ a := not_not.mp ((w4LocalUnit p hi n a).not.mp h.1)
    have hb : p ∣ b := not_not.mp ((w4LocalUnit p hi n b).not.mp h.2)
    rintro ⟨u, v, huv⟩
    obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective u
    obtain ⟨d, rfl⟩ := AdjoinRoot.mk_surjective v
    have hs : p ∣ c * a + d * b := dvd_add (ha.mul_left c) (hb.mul_left d)
    have hd : p ^ (n + 1) ∣ c * a + d * b - 1 :=
      AdjoinRoot.mk_eq_mk.mp (by simpa only [map_add, map_mul, map_one] using huv)
    have h1 : p ∣ 1 := by
      simpa only [sub_sub_cancel] using dvd_sub hs ((dvd_pow_self p (Nat.succ_ne_zero n)).trans hd)
    exact hi.not_isUnit (isUnit_of_dvd_one h1)
  · rintro (hx | hy)
    · obtain ⟨a, ha⟩ := isUnit_iff_exists_inv'.mp hx
      exact ⟨a, 0, by simpa using ha⟩
    · obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp hy
      exact ⟨0, b, by simpa using hb⟩

private noncomputable def w4LocalNonunits {F : Type*} [Field F] (p : Polynomial F)
    (hp : p.Monic) (hi : Irreducible p) (n : ℕ) :
    AdjoinRoot (p ^ n) ≃ {x : AdjoinRoot (p ^ (n + 1)) // ¬ IsUnit x} := by
  let f : AdjoinRoot (p ^ n) → {x : AdjoinRoot (p ^ (n + 1)) // ¬ IsUnit x} :=
    fun x => ⟨AdjoinRoot.mk _ (p * AdjoinRoot.modByMonicHom (hp.pow n) x),
      fun hx => (w4LocalUnit p hi n _).mp hx (dvd_mul_right _ _)⟩
  have f_mk (a : Polynomial F) :
      (f (AdjoinRoot.mk (p ^ n) a)).val = AdjoinRoot.mk (p ^ (n + 1)) (p * a) := by
    change AdjoinRoot.mk _ (p * AdjoinRoot.modByMonicHom (hp.pow n)
      (AdjoinRoot.mk (p ^ n) a)) = _
    rw [AdjoinRoot.mk_eq_mk, ← mul_sub, pow_succ', mul_dvd_mul_iff_left hi.ne_zero]
    apply AdjoinRoot.mk_eq_mk.mp
    exact AdjoinRoot.mk_leftInverse (hp.pow n) _
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective y
    have h' := congrArg Subtype.val h
    rw [f_mk, f_mk, AdjoinRoot.mk_eq_mk, ← mul_sub, pow_succ',
      mul_dvd_mul_iff_left hi.ne_zero] at h'
    exact AdjoinRoot.mk_eq_mk.mpr h'
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨b, rfl⟩ := not_not.mp ((w4LocalUnit p hi n a).not.mp hx)
    exact ⟨AdjoinRoot.mk _ b, Subtype.ext (f_mk b)⟩

private noncomputable def w4LocalPairEquiv {R : Type*} [CommSemiring R]
    (h : ∀ x y : R, IsCoprime x y ↔ IsUnit x ∨ IsUnit y) :
    {z : R × R // IsCoprime z.1 z.2} ≃ (Rˣ × R) ⊕ ({x : R // ¬ IsUnit x} × Rˣ) := by
  classical
  exact
    { toFun := fun z => if hx : IsUnit z.val.1 then Sum.inl (hx.unit, z.val.2)
        else Sum.inr (⟨z.val.1, hx⟩, ((h _ _).mp z.prop |>.resolve_left hx).unit)
      invFun := fun z => match z with
        | Sum.inl (u, y) => ⟨((u : R), y), (h _ _).mpr (Or.inl u.isUnit)⟩
        | Sum.inr (x, v) => ⟨(x.val, (v : R)), (h _ _).mpr (Or.inr v.isUnit)⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, hxy⟩
        by_cases hx : IsUnit x <;> simp [hx, IsUnit.unit_spec]
      right_inv := by
        rintro (⟨u, y⟩ | ⟨x, v⟩)
        · simp [u.isUnit, IsUnit.unit_of_val_units]
        · simp [x.prop, IsUnit.unit_of_val_units] }

private theorem w4LocalCount {F : Type} [Field F] [Fintype F] (p : Polynomial F)
    (hp : p.Monic) (hi : Irreducible p) (n : ℕ) :
    Nat.card {x : AdjoinRoot (p ^ (n + 1)) × AdjoinRoot (p ^ (n + 1)) //
        IsCoprime x.1 x.2} =
      Nat.card (AdjoinRoot (p ^ (n + 1)))ˣ *
        (Fintype.card F ^ (p.natDegree * (n + 1)) + Fintype.card F ^ (p.natDegree * n)) := by
  let R := AdjoinRoot (p ^ (n + 1))
  let e₁ := (AdjoinRoot.powerBasisAux' (hp.pow (n + 1))).equivFun.toEquiv
  let e₂ := (AdjoinRoot.powerBasisAux' (hp.pow n)).equivFun.toEquiv
  let : Finite R := Finite.of_injective e₁ e₁.injective
  have c₁ : Nat.card R = Fintype.card F ^ (p.natDegree * (n + 1)) := by
    rw [Nat.card_congr e₁, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      hp.natDegree_pow, mul_comm (n + 1)]
  have c₂ : Nat.card {x : R // ¬ IsUnit x} = Fintype.card F ^ (p.natDegree * n) := by
    rw [← Nat.card_congr (w4LocalNonunits p hp hi n), Nat.card_congr e₂,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hp.natDegree_pow,
      mul_comm n]
  change Nat.card {x : R × R // IsCoprime x.1 x.2} = _
  rw [Nat.card_congr (w4LocalPairEquiv (w4LocalCoprime p hi n)), Nat.card_sum,
    Nat.card_prod, Nat.card_prod, c₁, c₂]
  rw [Nat.mul_add (Nat.card Rˣ), mul_comm (Fintype.card F ^ (p.natDegree * n))]

theorem Conjectures.TwinPrimes.Fqgl2Gamma0HaarIndex : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (Q₀ : Polynomial F),
      Q₀.Monic → 1 ≤ Q₀.natDegree →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : (Fin Q₀.natDegree → F) → Polynomial F := fun c =>
        ∑ i : Fin Q₀.natDegree, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let coprimePairs : Finset ((Fin Q₀.natDegree → F) × (Fin Q₀.natDegree → F)) :=
        Finset.univ.filter (fun p => IsCoprime (mkV p.1) (mkV p.2) ∨
          ∃ u v : Polynomial F, Q₀ ∣ (u * mkV p.1 + v * mkV p.2 - 1))
      let unitsCard : ℕ := (Finset.univ.filter (fun r : Fin Q₀.natDegree → F => IsCoprime (mkV r) Q₀)).card
      ((coprimePairs.card : ℝ) / (unitsCard : ℝ)) =
        (q ^ Q₀.natDegree) *
          ∏ π ∈ (UniqueFactorizationMonoid.normalizedFactors Q₀).toFinset,
            (1 + (q ^ π.natDegree)⁻¹)) := by
  classical
  intro F _ _ Q₀ hQ _
  dsimp only
  rw [w4Repr_pair_card hQ, w4Repr_unit_card hQ, Nat.card_congr (w4UnitsSubtype (AdjoinRoot Q₀))]
  let : Finite (AdjoinRoot Q₀) := w4Repr_finite hQ
  let s := (UniqueFactorizationMonoid.normalizedFactors Q₀).toFinset
  let n (p : s) := (UniqueFactorizationMonoid.normalizedFactors Q₀).count (p : Polynomial F) - 1
  let R (p : s) := AdjoinRoot ((p : Polynomial F) ^ (n p + 1))
  let e : AdjoinRoot Q₀ ≃+* ∀ p : s, R p := GammaIndex.gammaCrt Q₀ hQ
  let q : ℝ := Fintype.card F
  let c (p : Polynomial F) : ℝ := 1 + (q ^ p.natDegree)⁻¹
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlocal (p : s) :
      (Nat.card (w4Good (R p)) : ℝ) =
        (Nat.card (R p)ˣ : ℝ) * ((Nat.card (R p) : ℝ) * c p) := by
    have hp := GammaIndex.gammaFactor_monic Q₀ hQ p
    have hi := GammaIndex.gammaFactor_irreducible Q₀ p
    have hcount := w4LocalCount (p : Polynomial F) hp hi (n p)
    have hcard : Nat.card (R p) = Fintype.card F ^ ((n p + 1) * (p : Polynomial F).natDegree) :=
      (w4Repr_card (hp.pow (n p + 1))).trans (congrArg _ (hp.natDegree_pow (n p + 1)))
    calc
      _ = (Nat.card (R p)ˣ : ℝ) *
          (q ^ ((p : Polynomial F).natDegree * (n p + 1)) +
            q ^ ((p : Polynomial F).natDegree * n p)) := by
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using
          congrArg (fun k : ℕ => (k : ℝ)) hcount
      _ = _ := by
        rw [w4PowerFactor q hq, hcard, Nat.cast_pow, Nat.mul_comm (n p + 1)]
  have h := w4Combine e (fun p => c p) hlocal
  rw [w4Repr_card hQ, Nat.cast_pow, Finset.prod_coe_sort s c] at h
  exact h
