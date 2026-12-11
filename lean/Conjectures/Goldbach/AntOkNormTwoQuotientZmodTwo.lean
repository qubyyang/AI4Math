import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

theorem Conjectures.Goldbach.AntOkNormTwoQuotientZmodTwo : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)),
    P.absNorm = 2 →
    Nonempty ((NumberField.RingOfIntegers K ⧸ P) ≃+* ZMod 2)) := by
  intro K _ _ P hnorm
  have hbot : P ≠ ⊥ := by
    intro hbot
    simp [hbot] at hnorm
  have hcard : Nat.card (NumberField.RingOfIntegers K ⧸ P) = 2 := by
    rwa [Ideal.absNorm_of_ne_bot hbot, Submodule.cardQuot_apply] at hnorm
  let _ := Nat.finite_of_card_ne_zero (hcard.trans_ne (by decide))
  let _ := Fintype.ofFinite (NumberField.RingOfIntegers K ⧸ P)
  have hsize : Fintype.card (NumberField.RingOfIntegers K ⧸ P) = 2 :=
    Nat.card_eq_fintype_card.symm.trans hcard
  exact ⟨(ZMod.ringEquivOfPrime _ Nat.prime_two hsize).symm⟩
