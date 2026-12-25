import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.LiouvilleDoubleSquareFactorInvariant : (by
  classical
  exact ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ArithmeticFunction.liouville (a ^ 2 * (b ^ 2 * c)) = ArithmeticFunction.liouville c) := by
  intro a b c ha hb _
  have square (n : ℕ) (hn : n ≠ 0) : ArithmeticFunction.liouville (n ^ 2) = 1 := by
    rw [ArithmeticFunction.liouville_apply (pow_ne_zero 2 hn),
      ArithmeticFunction.cardFactors_pow, pow_mul]
    simp
  rw [ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply_mul,
    square a ha, square b hb, one_mul, one_mul]
