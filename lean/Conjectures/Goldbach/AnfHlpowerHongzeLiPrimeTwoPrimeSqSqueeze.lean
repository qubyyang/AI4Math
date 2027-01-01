import Mathlib

theorem Conjectures.Goldbach.AnfHlpowerHongzeLiPrimeTwoPrimeSqSqueeze : (∀ n p a b : ℕ,
  p.Prime → a.Prime → b.Prime → 2 * n + 1 = p + a ^ 2 + b ^ 2 →
  p + 8 ≤ 2 * n + 1 ∧ a ^ 2 + 6 ≤ 2 * n + 1 ∧ b ^ 2 + 6 ≤ 2 * n + 1 ∧ Odd (p + a ^ 2 + b ^ 2)) := by
  intro n p a b hp ha hb h
  have hp2 : 2 ≤ p := hp.two_le
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have ha4 : 4 ≤ a ^ 2 := by
    nlinarith [Nat.mul_le_mul ha2 ha2]
  have hb4 : 4 ≤ b ^ 2 := by
    nlinarith [Nat.mul_le_mul hb2 hb2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · exact ⟨n, h.symm⟩
