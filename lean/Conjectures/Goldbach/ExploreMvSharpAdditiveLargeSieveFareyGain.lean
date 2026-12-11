import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreMvSharpAdditiveLargeSieveFareyGain : (letI := Classical.propDecidable;
∀ (N Q δ : ℝ), 1 ≤ N → 1 ≤ Q → δ = 1 / (Q ^ 2) →
  (N - 1 + δ⁻¹ = N - 1 + Q ^ 2) ∧
  (0 < N - 1 + δ⁻¹) ∧
  (N - 1 + δ⁻¹ < N + Q ^ 2)) := by
  intro N Q δ hN hQ hδ
  have hinv : δ⁻¹ = Q ^ 2 := by rw [hδ, one_div, inv_inv]
  rw [hinv]
  refine ⟨rfl, by nlinarith, by linarith⟩
