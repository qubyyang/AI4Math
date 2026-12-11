import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.Goldbach.AntParamQuadalgPrimeNormIrreducible : (by
  classical
  exact ∀ (a b : ℤ) (z : QuadraticAlgebra ℤ a b),
    (QuadraticAlgebra.norm z).natAbs.Prime → Irreducible z) := by
  intro a b z hz
  have unit_iff (x : QuadraticAlgebra ℤ a b) : IsUnit x ↔ x.norm.natAbs = 1 :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.trans Int.isUnit_iff_natAbs_eq
  refine ⟨fun hu => hz.ne_one ((unit_iff z).1 hu), ?_⟩
  intro x y hxy
  have hnorm : z.norm.natAbs = x.norm.natAbs * y.norm.natAbs := by
    rw [hxy, map_mul, Int.natAbs_mul]
  have hirr := (Nat.irreducible_iff_nat_prime _).2 hz
  rcases hirr.isUnit_or_isUnit hnorm with hx | hy
  · exact Or.inl ((unit_iff x).2 (Nat.isUnit_iff.1 hx))
  · exact Or.inr ((unit_iff y).2 (Nat.isUnit_iff.1 hy))
