import Mathlib

theorem Conjectures.Goldbach.LiLiuCentralPositiveObstructionCertificate : (∀ (u R σ z x : ℝ), 1 / 3 ≤ u → u ≤ 2 / 3 → 0 < R → 0 < σ → σ ≤ z → 1 / 3 ≤ 1 - u ∧ 1 - u ≤ 2 / 3 ∧ |u - 1 / 2| ≤ 1 / 6 ∧ 0 ≤ max x 0 ∧ x ≤ max x 0 ∧ 0 < z ∧ σ ≤ z ∧ 0 < R ∧ u - 1 / 3 ≤ 1 / 3 ∧ 0 ≤ (max x 0) ^ 2) := by
  intro u R σ z x hu1 hu2 hR hσ hσz
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, le_max_right x 0, le_max_left x 0, by linarith, hσz, hR, by linarith, sq_nonneg _⟩
