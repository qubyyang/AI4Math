import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

theorem Conjectures.Goldbach.AntCycloPolyEvalOneCompositeNonpower : (by
  classical
  exact ∀ (n : ℕ), 2 ≤ n →
    (∀ p k : ℕ, p.Prime → 1 ≤ k → n ≠ p ^ k) →
    Polynomial.eval (1 : ℤ) (Polynomial.cyclotomic n ℤ) = 1) := by
  intro n hn h
  apply Polynomial.eval_one_cyclotomic_not_prime_pow
  intro p hp k
  cases k with
  | zero =>
    simpa only [pow_zero] using (Nat.ne_of_lt hn : 1 ≠ n)
  | succ k =>
    exact (h p (k + 1) hp (Nat.succ_le_succ (Nat.zero_le k))).symm
