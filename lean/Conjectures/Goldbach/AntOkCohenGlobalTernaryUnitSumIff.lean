import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

open Ideal UniqueFactorizationMonoid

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

private theorem onePlusOne_of_card_two {R : Type*} [CommRing R] [Nontrivial R]
    (h : Nat.card R = 2) : (1 : R) + 1 = 0 :=
  ((zeroOrOne_iff_card_two R).mpr h _).resolve_right (by simp)

private theorem unit_eq_one_of_card_two {R : Type*} [CommRing R] [Nontrivial R]
    (h : Nat.card R = 2) {u : R} (hu : IsUnit u) : u = 1 :=
  ((zeroOrOne_iff_card_two R).mpr h u).resolve_left hu.ne_zero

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

theorem Conjectures.Goldbach.AntOkCohenGlobalTernaryUnitSumIff : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)),
    I ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ I,
        ∃ u v w : NumberField.RingOfIntegers K ⧸ I,
          IsUnit u ∧ IsUnit v ∧ IsUnit w ∧ u + v + w = a) ↔
      (∀ P : Ideal (NumberField.RingOfIntegers K), P.IsPrime → I ≤ P → P.absNorm ≠ 2))) := by
  classical
  intro K _ _ I hI
  let R := NumberField.RingOfIntegers K
  have : Infinite R := Infinite.of_injective (fun z : ℤ => (z : R)) Int.cast_injective
  constructor
  · intro h P hP hIP hNorm
    have : P.IsMaximal := hP.isMaximal (fun e => hI (le_bot_iff.mp (e ▸ hIP)))
    have hc : Nat.card (R ⧸ P) = 2 := P.absNorm_eq_natCard.symm.trans hNorm
    let f := Quotient.factor hIP
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := h 0
    have hsum : f u + f v + f w = 0 := by rw [← map_add, ← map_add, huvw, map_zero]
    rw [unit_eq_one_of_card_two hc (hu.map f), unit_eq_one_of_card_two hc (hv.map f),
      unit_eq_one_of_card_two hc (hw.map f), onePlusOne_of_card_two hc, zero_add] at hsum
    exact one_ne_zero hsum
  · intro h a
    obtain ⟨u, v, hu, hv, huv⟩ := twoUnits_of_no_norm_two I hI h (a - 1)
    exact ⟨u, v, 1, hu, hv, isUnit_one, by rw [huv, sub_add_cancel]⟩
