import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthSelbergUpperSieveMinusSatheP2NetMargin : (letI := Classical.propDecidable;
∀ (S_sz P2_sz P1_sz M₁ M₂ R₁ R₂ α : ℝ), 0 < α → α ≤ 1 → M₁ - R₁ ≤ S_sz → P2_sz ≤ M₂ + R₂ → S_sz - α * P2_sz ≤ P1_sz → (M₁ - α * M₂) - (R₁ + α * R₂) ≤ P1_sz ∧ (α * M₂ < M₁ → R₁ + α * R₂ ≤ (1 / 2) * (M₁ - α * M₂) → (1 / 2) * (M₁ - α * M₂) ≤ P1_sz ∧ 0 < P1_sz)) := by
  intro S_sz P2_sz P1_sz M₁ M₂ R₁ R₂ α hα _hα1 hS hP2 hP1
  have hmain : (M₁ - α * M₂) - (R₁ + α * R₂) ≤ P1_sz := by nlinarith
  refine ⟨hmain, fun hpos hR => ⟨by linarith, by linarith⟩⟩
