import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreGallagherHybridVsNaiveProductSaving : (letI := Classical.propDecidable;
∀ (N Q T : ℝ), 1 ≤ N → 1 ≤ Q → 1 ≤ T →
  ((N + Q ^ 2) * (1 + T) - (N + Q ^ 2 * T) = N * T + Q ^ 2) ∧
  (2 ≤ N * T + Q ^ 2) ∧
  (N + Q ^ 2 * T < (N + Q ^ 2) * (1 + T))) := by
  intro N Q T hN hQ hT
  refine ⟨by ring, by nlinarith, by nlinarith⟩
