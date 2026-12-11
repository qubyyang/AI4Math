import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

theorem Conjectures.Goldbach.AntCycloFieldFinrankTotient : (by
  classical
  exact ∀ (n : ℕ) [NeZero n],
    Module.finrank ℚ (CyclotomicField n ℚ) = Nat.totient n) := by
  intro n _
  let _ : NeZero (n : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
  let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact IsCyclotomicExtension.finrank (n := n) (K := ℚ) (CyclotomicField n ℚ)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
