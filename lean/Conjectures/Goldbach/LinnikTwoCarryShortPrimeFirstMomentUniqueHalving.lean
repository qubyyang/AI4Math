import Mathlib

theorem Conjectures.Goldbach.LinnikTwoCarryShortPrimeFirstMomentUniqueHalving : (∀ N₀ N : ℕ,
  65536 ≤ N₀ → N₀ ≤ N → Even N →
  ∃! k : ℕ, N = 2 * k ∧ 32768 ≤ k) := by
  intro N₀ N h₀ hN hEven
  obtain ⟨k, hk⟩ := hEven
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · omega
  · omega
  · intro j hj
    obtain ⟨hjEq, _⟩ := hj
    omega
