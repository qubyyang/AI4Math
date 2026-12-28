import Mathlib

theorem Conjectures.SampleCompression.UniformRoundingS7LatestTightenedWinnerCertificate : (∀ (s K n M S U C : ℕ), 0 < K → K < s → n = 2 * s + 1 → U < 7634 → U < M → M ≤ S → C + U = S → 1000 * U < S → U ≤ 7633 ∧ C = S - U ∧ S < C + 7634 ∧ 1000 * U < S ∧ U < M ∧ K + 1 ≤ s ∧ 2 * K + 3 ≤ n ∧ C ≤ S ∧ 0 < S) := by
  intros
  omega
