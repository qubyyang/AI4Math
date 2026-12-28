import Mathlib

theorem Conjectures.Goldbach.B12SecondaryVaughanBilateralCertificate : (∀ (n U B1 B2 a1 a2 : ℕ) (e x : ℝ), Even n → 0 < n → U < a1 → a1 ≤ B1 → B1 < a2 → a2 ≤ B2 → 0 < e → x ≤ e * (n : ℝ) → U < B1 ∧ U < B2 ∧ a1 < a2 ∧ a1 ≤ B2 ∧ B1 < B2 ∧ 0 < e * (n : ℝ) ∧ x ≤ e * (n : ℝ) ∧ Even n ∧ U < a2) := by
  intro n U B1 B2 a1 a2 e x hn hn_pos hU_a1 ha1_B1 hB1_a2 ha2_B2 he hx
  exact ⟨by omega, by omega, by omega, by omega, by omega, mul_pos he (Nat.cast_pos.mpr hn_pos), hx, hn, by omega⟩
