import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

open Ideal NumberField UniqueFactorizationMonoid

private theorem zeroOrOne_iff_card_two (R : Type*) [CommRing R] [Nontrivial R] :
    (∀ x : R, x = 0 ∨ x = 1) ↔ Nat.card R = 2 := by
  rw [Nat.card_eq_two_iff' (0 : R)]
  constructor
  · intro h
    exact ⟨1, one_ne_zero, fun x hx => (h x).resolve_left hx⟩
  · rintro ⟨y, hy, hu⟩ x
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((hu x hx).trans (hu 1 one_ne_zero).symm)

private theorem absNorm_ne_two_of_odd_primitive_root {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : 1 < p) (hodd : Odd p)
    {ζ : RingOfIntegers K} (hζ : IsPrimitiveRoot ζ p)
    (P : Ideal (RingOfIntegers K)) [P.IsPrime] : P.absNorm ≠ 2 := by
  intro hnorm
  let R := RingOfIntegers K
  have : Infinite R := Infinite.of_injective (fun z : ℤ => (z : R)) Int.cast_injective
  have hcard : Nat.card (R ⧸ P) = 2 := P.absNorm_eq_natCard.symm.trans hnorm
  have hz : Ideal.Quotient.mk P ζ = 1 :=
    ((zeroOrOne_iff_card_two (R ⧸ P)).mpr hcard _).resolve_left
      ((hζ.isUnit (by omega)).map (Ideal.Quotient.mk P)).ne_zero
  have hsum := congrArg (Ideal.Quotient.mk P) (hζ.geom_sum_eq_zero hp)
  have hpzero : (p : R ⧸ P) = 0 := by
    simpa [map_sum, map_pow, hz] using hsum
  let : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by simp [hcard])
  let : Fintype (R ⧸ P) := Fintype.ofFinite _
  have htwo : (2 : R ⧸ P) = 0 := by
    simpa [← Nat.card_eq_fintype_card, hcard] using Nat.cast_card_eq_zero (R ⧸ P)
  obtain ⟨k, hk⟩ := hodd
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, htwo, zero_mul, zero_add, Nat.cast_one] at hpzero
  exact one_ne_zero hpzero

private theorem cyclotomic_absNorm_ne_two : (by
  classical
  exact ∀ (n : ℕ) [NeZero n],
    (∃ p : ℕ, p.Prime ∧ p % 2 = 1 ∧ p ∣ n) →
    ∀ P : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      P.IsPrime → P.absNorm ≠ 2) := by
  intro n _ ⟨p, hp, hodd, hdiv⟩ P hP
  let : NeZero (n : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : P.IsPrime := hP
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)
  have hm : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdiv) hp.pos
  have hmul := Nat.div_mul_cancel hdiv
  have hroot := hζ.pow_of_dvd hm.ne' (show n / p ∣ n from ⟨p, hmul.symm⟩)
  rw [Nat.div_eq_of_eq_mul_right hm hmul.symm] at hroot
  let ζ : RingOfIntegers (CyclotomicField n ℚ) := ⟨_, hroot.isIntegral hp.pos⟩
  have hζ' : IsPrimitiveRoot ζ p :=
    IsPrimitiveRoot.of_map_of_injective hroot RingOfIntegers.coe_injective
  exact absNorm_ne_two_of_odd_primitive_root hp.one_lt (Nat.odd_iff.mpr hodd) hζ' P

private theorem twoUnits_primePower {R : Type*} [CommRing R] (P : Ideal R)
    [P.IsMaximal] {n : ℕ} (hn : n ≠ 0) (a : R ⧸ P ^ n)
    (h : Nat.card (R ⧸ P) ≠ 2) :
    ∃ u v : R ⧸ P ^ n, IsUnit u ∧ IsUnit v ∧ u + v = a := by
  classical
  let f : R ⧸ P ^ n →+* R ⧸ P := Quotient.factor (pow_le_self hn)
  have unitOfImage {x : R ⧸ P ^ n} (hx : f x ≠ 0) : IsUnit x := by
    obtain ⟨r, rfl⟩ := Quotient.mk_surjective x
    exact Quotient.isUnit_mk_pow_of_notMem P (fun hr => hx (Quotient.eq_zero_iff_mem.mpr hr))
  have chooseResidue : ∃ c : R ⧸ P, c ≠ 0 ∧ c ≠ f a := by
    by_cases ha : f a = 1
    · obtain ⟨c, hc⟩ := not_forall.mp (mt (zeroOrOne_iff_card_two (R ⧸ P)).mp h)
      exact ⟨c, fun hz => hc (Or.inl hz), fun he => hc (Or.inr (he.trans ha))⟩
    · exact ⟨1, one_ne_zero, Ne.symm ha⟩
  obtain ⟨c, hc, hca⟩ := chooseResidue
  obtain ⟨r, hr⟩ := Quotient.mk_surjective c
  let u : R ⧸ P ^ n := Quotient.mk _ r
  have hu : f u = c := hr
  refine ⟨u, a - u, unitOfImage (hu.trans_ne hc), unitOfImage ?_, by simp⟩
  rw [map_sub, hu, sub_ne_zero]
  exact Ne.symm hca

private theorem twoUnits_of_no_norm_two {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Infinite R] [Module.Free ℤ R] (I : Ideal R) (hI : I ≠ ⊥)
    (h : ∀ P : Ideal R, P.IsPrime → I ≤ P → P.absNorm ≠ 2)
    (a : R ⧸ I) :
    ∃ u v : R ⧸ I, IsUnit u ∧ IsUnit v ∧ u + v = a := by
  classical
  let ι := (factors I).toFinset
  let P (i : ι) : Ideal R := i
  let n (i : ι) := (factors I).count (P i)
  have hm (i : ι) : P i ∈ factors I := Multiset.mem_toFinset.mp i.prop
  have hn (i : ι) : n i ≠ 0 := (Multiset.count_pos.mpr (hm i)).ne'
  have hp (i : ι) : Prime (P i) := prime_of_factor _ (hm i)
  have hl (i : ι) : I ≤ P i := dvd_iff_le.mp (dvd_of_mem_factors (hm i))
  have (i : ι) : (P i).IsMaximal := (isPrime_of_prime (hp i)).isMaximal (hp i).ne_zero
  let e := IsDedekindDomain.quotientEquivPiFactors hI
  have hLocal (i : ι) := twoUnits_primePower (P i) (hn i) (e a i) (by
    rw [← absNorm_eq_natCard]
    exact h (P i) (isPrime_of_prime (hp i)) (hl i))
  choose u v hu hv huv using hLocal
  refine ⟨e.symm u, e.symm v, (Pi.isUnit_iff.mpr hu).map e.symm,
    (Pi.isUnit_iff.mpr hv).map e.symm, ?_⟩
  apply e.injective
  rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
  exact funext huv

theorem Conjectures.Goldbach.AntCycloCohenQuotientCompleteNonTwoPower : (by
  classical
  exact ∀ (n : ℕ) [NeZero n],
    (∀ k : ℕ, n ≠ 2 ^ k) →
    ∀ I : Ideal (NumberField.RingOfIntegers (CyclotomicField n ℚ)),
      I ≠ ⊥ →
      ∀ a : NumberField.RingOfIntegers (CyclotomicField n ℚ) ⧸ I,
        ∃ u v : NumberField.RingOfIntegers (CyclotomicField n ℚ) ⧸ I,
          IsUnit u ∧ IsUnit v ∧ u + v = a) := by
  classical
  intro n _ hn I hI a
  let R := RingOfIntegers (CyclotomicField n ℚ)
  have : Infinite R := Infinite.of_injective (fun z : ℤ => (z : R)) Int.cast_injective
  obtain ⟨p, hp, hdiv, hodd⟩ :=
    (n.eq_two_pow_or_exists_odd_prime_and_dvd).resolve_left (fun ⟨k, hk⟩ => hn k hk)
  exact twoUnits_of_no_norm_two I hI
    (fun P hP _ => cyclotomic_absNorm_ne_two n ⟨p, hp, Nat.odd_iff.mp hodd, hdiv⟩ P hP) a
