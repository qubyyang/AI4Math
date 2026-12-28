import Mathlib

theorem Conjectures.Goldbach.BlueHeckeFiberShortDisplacementsCertificate : (∀ (N0 n L Q q h k : ℕ), 4 ≤ N0 → N0 ≤ n → Even n → L = Nat.log 2 n → Q = n / L ^ 8 → 1 ≤ Q → Q < q → q ≤ 2 * Q → 1 ≤ h → h ≤ L ^ 5 → k + h * q ≤ n → Even n ∧ L = Nat.log 2 n ∧ Q = n / L ^ 8 ∧ Q < q ∧ q ≤ 2 * Q ∧ 1 ≤ h ∧ h ≤ L ^ 5 ∧ k + h * q ≤ n ∧ k ≤ n) := by
  intro N0 n L Q q h k hN0 hn heven hL hQ hQ1 hQq hqQ hh hhL hkhq
  exact ⟨heven, hL, hQ, hQq, hqQ, hh, hhL, hkhq, by omega⟩
