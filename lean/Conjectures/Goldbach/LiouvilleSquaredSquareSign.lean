import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.LiouvilleSquaredSquareSign : (by
  classical
  exact ∀ m : ℕ, m ≠ 0 → ArithmeticFunction.liouville ((m * m) ^ 2) = 1) := by
  intro m hm
  rw [pow_two, ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply (mul_ne_zero hm hm), ← mul_pow]
  simp
