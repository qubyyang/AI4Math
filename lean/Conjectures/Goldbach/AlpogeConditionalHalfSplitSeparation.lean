import Mathlib

theorem Conjectures.Goldbach.AlpogeConditionalHalfSplitSeparation : (∀ N p q : ℕ,
  Nat.Prime p → Nat.Prime q → p + q = N →
  ((p ≤ N / 2 ∧ N / 2 ≤ q) ∨ (q ≤ N / 2 ∧ N / 2 ≤ p)) ∧ p + 2 ≤ N ∧ q + 2 ≤ N) := by
  intro N p q hp hq hsum
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total p q with h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · omega
  · omega
