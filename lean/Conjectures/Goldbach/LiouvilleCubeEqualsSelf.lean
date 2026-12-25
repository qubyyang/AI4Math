import Mathlib.NumberTheory.ArithmeticFunction.Liouville

open ArithmeticFunction

theorem Conjectures.Goldbach.LiouvilleCubeEqualsSelf : (by
  classical
  exact ∀ n : ℕ, n ≠ 0 → ArithmeticFunction.liouville (n ^ 3) = ArithmeticFunction.liouville n) := by
  intro n hn
  rw [pow_succ n 2, pow_two, liouville_apply_mul, liouville_apply_mul,
    liouville_apply hn, ← mul_pow]
  simp
