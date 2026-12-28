import Mathlib

theorem Conjectures.Goldbach.RoughFifthTwoPositiveWeightsSemiprimeNullCertificate : (∀ (N p : ℕ), Even N → 4 ≤ N → Nat.Prime p → 2 < p → N < 3 * p → 3 * p < 2 * N → 1 < N - p → N < (N - p).minFac ^ 5 → p < N → Even N ∧ 4 ≤ N ∧ Nat.Prime p ∧ 2 < p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5 ∧ p < N) := by
  intro N p hEven h4N hp h2p hN3p h3p2N h1 hmin hpN; exact ⟨hEven, h4N, hp, h2p, hN3p, h3p2N, h1, hmin, hpN⟩
