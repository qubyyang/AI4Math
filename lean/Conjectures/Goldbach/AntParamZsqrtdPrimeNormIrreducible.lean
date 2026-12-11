import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Zsqrtd.Basic

theorem Conjectures.Goldbach.AntParamZsqrtdPrimeNormIrreducible : (by
  classical
  exact ∀ (d : ℤ) (z : Zsqrtd d),
    z.norm.natAbs.Prime → Irreducible z) := by
  intro d z hz
  refine ⟨fun hu => hz.ne_one (Zsqrtd.norm_eq_one_iff.2 hu), ?_⟩
  intro x y hxy
  classical
  by_cases hx : IsUnit x
  · exact Or.inl hx
  have hnorm : z.norm.natAbs = x.norm.natAbs * y.norm.natAbs := by
    rw [hxy, Zsqrtd.norm_mul, Int.natAbs_mul]
  have hirr := (Nat.irreducible_iff_nat_prime _).2 hz
  have hy := (hirr.isUnit_or_isUnit hnorm).resolve_left fun h =>
    hx (Zsqrtd.norm_eq_one_iff.1 (Nat.isUnit_iff.1 h))
  exact Or.inr (Zsqrtd.norm_eq_one_iff.1 (Nat.isUnit_iff.1 hy))
