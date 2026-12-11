import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Goldbach.ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo : (letI := Classical.propDecidable;
∀ θ : ℝ, 0 < θ → θ ≤ 1 → (4 : ℝ) / ((1 : ℝ) / 2) = 8 ∧ (4 : ℝ) / ((5 : ℝ) / 8) = 32 / 5 ∧ (4 : ℝ) / 1 = 4 ∧ 4 ≤ 4 / θ ∧ (θ < 1 → 4 < 4 / θ) ∧ (1 / 2 < θ → 4 / θ < 8)) := by
  intro θ hθ0 hθ1
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hθ0]; linarith
  · intro h; rw [lt_div_iff₀ hθ0]; linarith
  · intro h; rw [div_lt_iff₀ hθ0]; linarith
