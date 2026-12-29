import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingS7FreshlyTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 7414 → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ 7413 ∧ C = S - U ∧ S < C + 7414 ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intros
  omega
