import Mathlib

theorem Conjectures.Goldbach.BlueRoughStripOddComplementDyadic : (∀ N p s j : ℕ,
  Even N → Odd p → N < 3 * p → 3 * p < 2 * N → 1 < N - p →
  Nat.Prime s → 2 ^ j ≤ s → s ≤ 2 ^ (j + 1) - 1 → s ^ 5 ≤ N → N < s ^ 6 →
  Odd (N - p) ∧ p < N ∧ N - p < N ∧ 2 ≤ s ∧
  2 ^ j ≤ s ∧ s < 2 ^ (j + 1) ∧ s ^ 5 ≤ N ∧ N < s ^ 6 ∧
  N < 3 * p ∧ 3 * p < 2 * N) := by
  intro N p s j hEven hOdd hLower hUpper hSub hs hShellLower hShellUpper hPowLower hPowUpper
  have hp : p < N := by omega
  have hComplement : Odd (N - p) := by
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hOdd
    refine ⟨(N - p) / 2, ?_⟩
    omega
  have hShellPos : 0 < (2 : ℕ) ^ (j + 1) := by positivity
  exact ⟨hComplement, hp, by omega, hs.two_le, hShellLower, by omega,
    hPowLower, hPowUpper, hLower, hUpper⟩
