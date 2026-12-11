import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthBurgessTatuzawaCharacterSumMajorArcClosure : (letI := Classical.propDecidable;
∀ (q α δ C₁ C₂ E_reg E_exc : ℝ) (r : ℕ), 2 ≤ q → 2 ≤ r → 1 / 4 + 1 / (4 * (r : ℝ)) < α → 0 < δ → 0 ≤ C₁ → 0 ≤ C₂ → E_reg ≤ C₁ * q ^ (α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) → E_exc ≤ C₂ * q ^ (α - δ) → let η := min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ; 0 < η ∧ E_reg + E_exc ≤ (C₁ + C₂) * q ^ (α - η)) := by
  intro q α δ C₁ C₂ E_reg E_exc r hq hr hα hδ hC₁ hC₂ hreg hexc
  dsimp only
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hη1_pos : 0 < α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) := by
    have heq : α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) =
        (α - (1 / 4 + 1 / (4 * (r : ℝ)))) / (r : ℝ) := by
      field_simp [hr0.ne']
    rw [heq]
    exact div_pos (by linarith) hr0
  set η := min (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) δ
  have hη_pos : 0 < η := lt_min hη1_pos hδ
  have hexp1 : α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) ≤ α - η := by
    have h1 : η ≤ α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) := min_le_left _ _
    have heq : α * (1 - 1 / (r : ℝ)) + ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2) =
        α - (α / (r : ℝ) - ((r : ℝ) + 1) / (4 * (r : ℝ) ^ 2)) := by
      field_simp [hr0.ne']; ring
    linarith
  have hexp2 : α - δ ≤ α - η := by
    have h2 : η ≤ δ := min_le_right _ _
    linarith
  have h1 : E_reg ≤ C₁ * q ^ (α - η) :=
    hreg.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp1) hC₁)
  have h2 : E_exc ≤ C₂ * q ^ (α - η) :=
    hexc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp2) hC₂)
  exact ⟨hη_pos, by linarith⟩
