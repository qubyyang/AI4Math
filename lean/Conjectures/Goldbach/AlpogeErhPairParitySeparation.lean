import Mathlib

theorem Conjectures.Goldbach.AlpogeErhPairParitySeparation : (∀ N p q : ℕ,
  Nat.Prime p → Nat.Prime q → p + q = N → Even N →
  ((Even p ∧ Even q) ∨ (Odd p ∧ Odd q)) ∧ p < N ∧ q < N) := by
  intro N p q hp hq hsum hN
  have hp_pos := hp.pos
  have hq_pos := hq.pos
  refine ⟨?_, by omega, by omega⟩
  rcases hN with ⟨k, hk⟩
  rcases hp.eq_two_or_odd with hp_two | hp_odd
  · rcases hq.eq_two_or_odd with hq_two | hq_odd
    · exact Or.inl ⟨hp.even_iff.mpr hp_two, hq.even_iff.mpr hq_two⟩
    · omega
  · rcases hq.eq_two_or_odd with hq_two | hq_odd
    · omega
    · exact Or.inr ⟨hp.odd_of_ne_two (by omega), hq.odd_of_ne_two (by omega)⟩
