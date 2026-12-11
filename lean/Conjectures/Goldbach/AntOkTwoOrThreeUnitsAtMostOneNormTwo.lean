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
    (h : Nat.card (R ⧸ P) ≠ 2 ∨ Quotient.factor (pow_le_self hn) a = 0) :
    ∃ u v : R ⧸ P ^ n, IsUnit u ∧ IsUnit v ∧ u + v = a := by
  classical
  let f : R ⧸ P ^ n →+* R ⧸ P := Quotient.factor (pow_le_self hn)
  have unitOfImage {x : R ⧸ P ^ n} (hx : f x ≠ 0) : IsUnit x := by
    obtain ⟨r, rfl⟩ := Quotient.mk_surjective x
    exact Quotient.isUnit_mk_pow_of_notMem P (fun hr => hx (Quotient.eq_zero_iff_mem.mpr hr))
  have chooseResidue : ∃ c : R ⧸ P, c ≠ 0 ∧ c ≠ f a := by
    by_cases ha : f a = 1
    · have hc : Nat.card (R ⧸ P) ≠ 2 :=
        h.resolve_right (by change f a ≠ 0; exact ha.trans_ne one_ne_zero)
      obtain ⟨c, hc⟩ := not_forall.mp (mt (zeroOrOne_iff_card_two (R ⧸ P)).mp hc)
      exact ⟨c, fun hz => hc (Or.inl hz), fun he => hc (Or.inr (he.trans ha))⟩
    · exact ⟨1, one_ne_zero, Ne.symm ha⟩
  obtain ⟨c, hc, hca⟩ := chooseResidue
  obtain ⟨r, hr⟩ := Quotient.mk_surjective c
  let u : R ⧸ P ^ n := Quotient.mk _ r
  have hu : f u = c := hr
  refine ⟨u, a - u, unitOfImage (hu.trans_ne hc), unitOfImage ?_, by simp⟩
  rw [map_sub, hu, sub_ne_zero]
  exact Ne.symm hca

theorem Conjectures.Goldbach.AntOkTwoOrThreeUnitsAtMostOneNormTwo : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)),
    I ≠ ⊥ →
    ((∀ a : NumberField.RingOfIntegers K ⧸ I,
        (∃ u v : NumberField.RingOfIntegers K ⧸ I, IsUnit u ∧ IsUnit v ∧ u + v = a) ∨
        (∃ u v w : NumberField.RingOfIntegers K ⧸ I,
          IsUnit u ∧ IsUnit v ∧ IsUnit w ∧ u + v + w = a)) ↔
      (∀ P Q : Ideal (NumberField.RingOfIntegers K),
        P.IsPrime → Q.IsPrime → I ≤ P → I ≤ Q →
        P.absNorm = 2 → Q.absNorm = 2 → P = Q))) := by
  classical
  intro K _ _ I hI
  let R := NumberField.RingOfIntegers K
  have : Infinite R := Infinite.of_injective (fun z : ℤ => (z : R)) Int.cast_injective
  constructor
  · intro h P Q hP hQ hIP hIQ hPN hQN
    by_contra hne
    have hPm : P.IsMaximal := hP.isMaximal (fun e => hI (le_bot_iff.mp (e ▸ hIP)))
    have hQm : Q.IsMaximal := hQ.isMaximal (fun e => hI (le_bot_iff.mp (e ▸ hIQ)))
    have hcP : Nat.card (R ⧸ P) = 2 := (P.absNorm_eq_natCard.symm.trans hPN)
    have hcQ : Nat.card (R ⧸ Q) = 2 := (Q.absNorm_eq_natCard.symm.trans hQN)
    let e := quotientInfEquivQuotientProd P Q (isCoprime_iff_sup_eq.mpr (hPm.coprime_of_ne hQm hne))
    let f := e.toRingHom.comp (Quotient.factor (le_inf hIP hIQ))
    have hf : Function.Surjective f := e.surjective.comp (Quotient.factor_surjective _)
    obtain ⟨a, ha⟩ := hf (1, 0)
    rcases h a with ⟨u, v, hu, hv, rfl⟩ | ⟨u, v, w, hu, hv, hw, rfl⟩
    · let g := (RingHom.fst (R ⧸ P) (R ⧸ Q)).comp f
      have hg : g (u + v) = 1 := congrArg Prod.fst ha
      rw [map_add, unit_eq_one_of_card_two hcP (hu.map g),
        unit_eq_one_of_card_two hcP (hv.map g), onePlusOne_of_card_two hcP] at hg
      exact zero_ne_one hg
    · let g := (RingHom.snd (R ⧸ P) (R ⧸ Q)).comp f
      have hg : g (u + v + w) = 0 := congrArg Prod.snd ha
      rw [map_add, map_add, unit_eq_one_of_card_two hcQ (hu.map g),
        unit_eq_one_of_card_two hcQ (hv.map g), unit_eq_one_of_card_two hcQ (hw.map g),
        onePlusOne_of_card_two hcQ, zero_add] at hg
      exact one_ne_zero hg
  · intro h a
    let ι := (factors I).toFinset
    let P (i : ι) : Ideal R := i
    let n (i : ι) := (factors I).count (P i)
    have hm (i : ι) : P i ∈ factors I := Multiset.mem_toFinset.mp i.prop
    have hn (i : ι) : n i ≠ 0 := (Multiset.count_pos.mpr (hm i)).ne'
    have hp (i : ι) : Prime (P i) := prime_of_factor _ (hm i)
    have hl (i : ι) : I ≤ P i := dvd_iff_le.mp (dvd_of_mem_factors (hm i))
    have (i : ι) : (P i).IsMaximal := (isPrime_of_prime (hp i)).isMaximal (hp i).ne_zero
    let e := IsDedekindDomain.quotientEquivPiFactors hI
    let f (i : ι) : R ⧸ P i ^ n i →+* R ⧸ P i := Quotient.factor (pow_le_self (hn i))
    have hBinary (b : R ⧸ I) (hb : ∀ i : ι, (P i).absNorm = 2 → f i (e b i) = 0) :
        ∃ u v : R ⧸ I, IsUnit u ∧ IsUnit v ∧ u + v = b := by
      have hLocal (i : ι) := twoUnits_primePower (P i) (hn i) (e b i) (by
        by_cases hi : (P i).absNorm = 2
        · exact Or.inr (hb i hi)
        · exact Or.inl (by simpa only [← absNorm_eq_natCard] using hi))
      choose u v hu hv huv using hLocal
      refine ⟨e.symm u, e.symm v, (Pi.isUnit_iff.mpr hu).map e.symm,
        (Pi.isUnit_iff.mpr hv).map e.symm, ?_⟩
      apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
      exact funext huv
    by_cases hz : ∀ i : ι, (P i).absNorm = 2 → f i (e a i) = 0
    · exact Or.inl (hBinary a hz)
    · push Not at hz
      obtain ⟨j, hj, hj0⟩ := hz
      have hc : Nat.card (R ⧸ P j) = 2 := (absNorm_eq_natCard _).symm.trans hj
      have hj1 : f j (e a j) = 1 :=
        ((zeroOrOne_iff_card_two _).mpr hc _).resolve_left hj0
      obtain ⟨u, v, hu, hv, huv⟩ := hBinary (a - 1) (by
        intro i hi
        have hij : i = j := Subtype.ext
          (h (P i) (P j) (isPrime_of_prime (hp i)) (isPrime_of_prime (hp j))
            (hl i) (hl j) hi hj)
        subst i
        rw [map_sub, map_one]
        change f j (e a j - 1) = 0
        rw [map_sub, map_one, hj1, sub_self])
      exact Or.inr ⟨u, v, 1, hu, hv, isUnit_one, by rw [huv, sub_add_cancel]⟩
