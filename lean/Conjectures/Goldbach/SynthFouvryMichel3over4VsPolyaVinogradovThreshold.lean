import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthFouvryMichel3over4VsPolyaVinogradovThreshold : (letI := Classical.propDecidable;
∀ (γ α β : ℝ), α + β = γ →
  ((1 - 2 * γ) / 6 ≤ max (-β) ((1 : ℝ) / 4 - α / 2)) ∧
  (max (-β) ((1 : ℝ) / 4 - α / 2) = (1 - 2 * γ) / 6 ↔
    α = (4 * γ + 1) / 6 ∧ β = (2 * γ - 1) / 6)) := by
  intro γ α β hγ
  constructor
  · by_cases h : -β ≤ (1 : ℝ) / 4 - α / 2
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (le_of_not_ge h)]; linarith
  · constructor
    · intro hmax
      have h1 : -β ≤ (1 - 2 * γ) / 6 := hmax ▸ le_max_left _ _
      have h2 : (1 : ℝ) / 4 - α / 2 ≤ (1 - 2 * γ) / 6 := hmax ▸ le_max_right _ _
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      have h1 : -((2 * γ - 1) / 6) = (1 - 2 * γ) / 6 := by ring
      have h2 : (1 : ℝ) / 4 - (4 * γ + 1) / 6 / 2 = (1 - 2 * γ) / 6 := by ring
      rw [h1, h2, max_self]
