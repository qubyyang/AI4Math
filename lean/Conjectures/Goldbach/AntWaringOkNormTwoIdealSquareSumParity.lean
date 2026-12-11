import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

theorem Conjectures.Goldbach.AntWaringOkNormTwoIdealSquareSumParity : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K))
    (m : ℕ) (p q : NumberField.RingOfIntegers K),
    P.absNorm = 2 → 1 ≤ m → Prime p → Prime q → p ∉ P → q ∉ P →
    p ^ m + q ^ m ∈ P) := by
  intro K _ _ P m p q hnorm _ _ _ hp hq
  have hbot : P ≠ ⊥ := by
    intro hbot
    simp [hbot] at hnorm
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
    rwa [Ideal.absNorm_of_ne_bot hbot, Submodule.cardQuot_apply] at hnorm
  let _ := Nat.finite_of_card_ne_zero (hcard.trans_ne (by decide))
  let _ := Fintype.ofFinite (NumberField.RingOfIntegers K ⧸ P)
  have hsize : Fintype.card (NumberField.RingOfIntegers K ⧸ P) = 2 :=
    Nat.card_eq_fintype_card.symm.trans hcard
  let e := (ZMod.ringEquivOfPrime _ Nat.prime_two hsize).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk P)
  have hzero (x : NumberField.RingOfIntegers K) : f x = 0 ↔ x ∈ P := by
    change e (Ideal.Quotient.mk P x) = 0 ↔ x ∈ P
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hone (x : NumberField.RingOfIntegers K) (hx : x ∉ P) : f x = 1 :=
    (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ (mt (hzero x).mp hx)
  apply (hzero _).mp
  rw [map_add, map_pow, map_pow, hone p hp, hone q hq, one_pow]
  decide
