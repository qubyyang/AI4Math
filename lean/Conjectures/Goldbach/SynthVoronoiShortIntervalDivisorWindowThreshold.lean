import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.SynthVoronoiShortIntervalDivisorWindowThreshold : (letI := Classical.propDecidable;
∀ (X H γ_E C_V Δ_diff : ℝ), 2 ≤ X → 0 < H → H ≤ X → 0 ≤ γ_E → 0 < C_V → |Δ_diff| ≤ 2 * C_V * (2 * X) ^ ((1 : ℝ) / 3) * Real.log (2 * X) → let M_D : ℝ → ℝ := fun x => x * (Real.log x + 2 * γ_E - 1); (H * (Real.log X + 2 * γ_E) ≤ M_D (X + H) - M_D X ∧ M_D (X + H) - M_D X ≤ H * (Real.log (X + H) + 2 * γ_E)) ∧ (4 * C_V * (2 * X) ^ ((1 : ℝ) / 3) * Real.log (2 * X) / Real.log X < H → (1 / 2) * H * Real.log X < M_D (X + H) - M_D X + Δ_diff)) := by
  intro X H γ_E C_V Δ_diff hX hH _ hγ _ hError
  dsimp only
  have hXpos : 0 < X := by linarith
  have hEnd : 0 < X + H := add_pos hXpos hH
  have hLower : H ≤ (X + H) * (Real.log (X + H) - Real.log X) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hXpos hEnd)
    rw [Real.log_div hXpos.ne' hEnd.ne', div_sub_one hEnd.ne'] at h
    have hScaled := (le_div_iff₀ hEnd).mp h
    linarith
  have hUpper : X * (Real.log (X + H) - Real.log X) ≤ H := by
    have h := Real.log_le_sub_one_of_pos (div_pos hEnd hXpos)
    rw [Real.log_div hEnd.ne' hXpos.ne', div_sub_one hXpos.ne'] at h
    have hScaled := (le_div_iff₀ hXpos).mp h
    linarith
  have hMainLower :
      H * (Real.log X + 2 * γ_E) ≤
        (X + H) * (Real.log (X + H) + 2 * γ_E - 1) -
          X * (Real.log X + 2 * γ_E - 1) := by
    linarith
  refine ⟨⟨hMainLower, ?_⟩, ?_⟩
  · linarith
  · intro hWindow
    have hLog : 0 < Real.log X := Real.log_pos (by linarith)
    have hScaled := (div_lt_iff₀ hLog).mp hWindow
    have hDelta := (abs_le.mp hError).1
    have hGamma : 0 ≤ H * γ_E := mul_nonneg hH.le hγ
    linarith
