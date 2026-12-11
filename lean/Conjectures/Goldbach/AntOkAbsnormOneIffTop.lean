import Mathlib.NumberTheory.NumberField.Ideal.Basic

theorem Conjectures.Goldbach.AntOkAbsnormOneIffTop : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K]
    (I : Ideal (NumberField.RingOfIntegers K)),
    I.absNorm = 1 ↔ I = ⊤) := by
  intro K _ _ I
  exact Ideal.absNorm_eq_one_iff
