import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreMaassEigenvalueSpectralParameterDuality : (letI := Classical.propDecidable;
∀ (θ : ℝ), 0 ≤ θ → θ ≤ ((1 : ℝ) / 2) →
  let lam : ℝ := ((1 : ℝ) / 4) - θ ^ 2;
  ((((3 : ℝ) / 16) ≤ lam) ↔ θ ≤ ((1 : ℝ) / 4)) ∧
  ((((975 : ℝ) / 4096) ≤ lam) ↔ θ ≤ ((7 : ℝ) / 64))) := by
  intro θ hθ0 _hθ1
  dsimp only
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith
