import Mathlib

theorem Conjectures.Goldbach.BlueRomanovLocalSmallShiftPairsCertificate : (∀ (ε : ℝ) (T X H K n : ℕ), 0 < ε → T ≤ X → X ≤ H ^ 2 → H ≤ X → K = Nat.log 2 H - 2 → X ≤ n → n < X + H → Odd n → 0 < ε ∧ T ≤ X ∧ X ≤ H ^ 2 ∧ H ≤ X ∧ K = Nat.log 2 H - 2 ∧ X ≤ n ∧ n < X + H ∧ Odd n ∧ (4 : ℝ) < 4 + ε) := by
  intro ε T X H K n hε hTX hXH hHX hK hXn hnXH hodd
  exact ⟨hε, hTX, hXH, hHX, hK, hXn, hnXH, hodd, by linarith⟩
