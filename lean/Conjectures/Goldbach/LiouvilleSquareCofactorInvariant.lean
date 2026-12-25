import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.LiouvilleSquareCofactorInvariant : (by
  classical
  exact ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
    ArithmeticFunction.liouville (m ^ 2 * n) = ArithmeticFunction.liouville n) := by
  intro m n hm _
  rw [ArithmeticFunction.liouville_apply_mul, pow_two,
    ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply hm,
    ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
