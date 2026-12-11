import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.PID

theorem Conjectures.Goldbach.AntOkPidIffIrreduciblePrime : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K],
    IsPrincipalIdealRing (NumberField.RingOfIntegers K) ↔
      (∀ x : NumberField.RingOfIntegers K, Irreducible x → Prime x)) := by
  intro K _ _
  constructor
  · intro h x hx
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hx
  · intro h
    have : UniqueFactorizationMonoid (NumberField.RingOfIntegers K) :=
      { irreducible_iff_prime := ⟨h _, Prime.irreducible⟩ }
    exact IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid
      (NumberField.RingOfIntegers K)
