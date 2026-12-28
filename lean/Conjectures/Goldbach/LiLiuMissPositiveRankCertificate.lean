import Mathlib

theorem Conjectures.Goldbach.LiLiuMissPositiveRankCertificate : (∀ (l : ℕ) (mass energy σ cm : ℝ), 1 ≤ l → 0 < mass → 0 ≤ energy → 0 < σ → cm ≤ mass * σ / (32 * (l : ℝ)) → 0 ≤ (256 * (l : ℝ) ^ 2 * energy / mass) ∧ 1 ≤ 1 + (256 * (l : ℝ) ^ 2 * energy / mass) ∧ 0 < (Real.exp 2 / (2 * Real.pi) * (1 + (256 * (l : ℝ) ^ 2 * energy / mass))) ∧ 0 < Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + (256 * (l : ℝ) ^ 2 * energy / mass))) ∧ 0 < σ / (4 * Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + (256 * (l : ℝ) ^ 2 * energy / mass)))) ∧ 0 < mass * σ / (32 * (l : ℝ)) ∧ cm ≤ mass * σ / (32 * (l : ℝ)) ∧ 0 < σ) := by
  intro l mass energy σ cm hl hmass henergy hσ hcm
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hl)
  have h1 : 0 ≤ 256 * (l : ℝ) ^ 2 * energy / mass := by positivity
  have h2 : 1 ≤ 1 + 256 * (l : ℝ) ^ 2 * energy / mass := by linarith
  have h3 : 0 < Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass) := by positivity
  have h4 : 0 < Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)) := Real.sqrt_pos.mpr h3
  have h5 : 0 < σ / (4 * Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass))) := by positivity
  have h6 : 0 < mass * σ / (32 * (l : ℝ)) := by positivity
  exact ⟨h1, h2, h3, h4, h5, h6, hcm, hσ⟩
