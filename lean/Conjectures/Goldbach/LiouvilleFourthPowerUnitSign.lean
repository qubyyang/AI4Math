import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.LiouvilleFourthPowerUnitSign : (by
  classical
  exact ∀ m : ℕ, m ≠ 0 → ArithmeticFunction.liouville (m ^ 4) = 1) := by
  intro m hm
  rw [ArithmeticFunction.liouville_apply (pow_ne_zero 4 hm),
    ArithmeticFunction.cardFactors_pow, pow_mul,
    show (-1 : ℤ) ^ 4 = 1 by decide, one_pow]
