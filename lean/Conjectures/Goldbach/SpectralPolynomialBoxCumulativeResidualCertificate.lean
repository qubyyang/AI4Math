import Mathlib

theorem Conjectures.Goldbach.SpectralPolynomialBoxCumulativeResidualCertificate : (∀ (N : ℕ) (X Y C s : ℝ), 4 ≤ N → Even N → (N : ℝ) ^ 2 ≤ X → X ≤ (N : ℝ) ^ 3 → (N : ℝ) ^ 2 ≤ Y → Y ≤ (N : ℝ) ^ 3 → 0 < C → 0 < s → 0 < X ∧ 0 < Y ∧ (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 ∧ 0 < Real.log (N : ℝ) ∧ 0 < C * s * X * Y / (Real.log (N : ℝ)) ^ 3 ∧ 0 < X * Y ∧ (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧ X ≤ (N : ℝ) ^ 3) := by
  intro N X Y C s hN _ hX1 hX2 hY1 _ hC hs
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hX1
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hY1
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  refine ⟨hX, hY, hX1.trans hX2, hlog, by positivity, by positivity, by norm_num, by norm_num, hX2⟩
