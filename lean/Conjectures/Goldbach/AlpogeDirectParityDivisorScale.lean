import Mathlib

theorem Conjectures.Goldbach.AlpogeDirectParityDivisorScale : (∀ N q : ℕ,
  0 < N → q ∣ N → 25 ≤ q →
  25 ≤ N ∧ q ≤ N ∧ ∃ k : ℕ, N = q * k ∧ 0 < k) := by
  intro N q hN hd hq
  have hle : q ≤ N := Nat.le_of_dvd hN hd
  refine ⟨le_trans hq hle, hle, ?_⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, hk, Nat.pos_of_ne_zero ?_⟩
  intro hzero
  simpa [hk, hzero] using hN
