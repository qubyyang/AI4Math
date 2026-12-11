import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreGallagherDyadicExponentBalanceWindow : (letI := Classical.propDecidable;
∀ (X α β γ : ℝ), 16 ≤ X → 0 ≤ α → 0 ≤ β → 0 ≤ γ →
  (((X ^ β) ^ (2 : ℕ)) * (X ^ γ) = X ^ (2 * β + γ)) ∧
  ((((X ^ β) ^ (2 : ℕ)) * (X ^ γ) ≤ X ^ α) ↔ 2 * β + γ ≤ α) ∧
  (2 * β + γ ≤ α → X ^ α + ((X ^ β) ^ (2 : ℕ)) * (X ^ γ) ≤ 2 * (X ^ α))) := by
  intro X α β γ hX _hα _hβ _hγ
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) < X := by linarith
  have heq : ((X ^ β) ^ (2 : ℕ)) * (X ^ γ) = X ^ (2 * β + γ) := by
    rw [sq, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
    congr 1; linarith
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact Real.rpow_le_rpow_left_iff hX1
  · intro h
    have hle : ((X ^ β) ^ (2 : ℕ)) * (X ^ γ) ≤ X ^ α := by
      rw [heq]; exact Real.rpow_le_rpow_of_exponent_le hX1.le h
    linarith
