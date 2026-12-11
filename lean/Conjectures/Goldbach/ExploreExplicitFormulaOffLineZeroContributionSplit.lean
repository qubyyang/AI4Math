import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreExplicitFormulaOffLineZeroContributionSplit : (letI := Classical.propDecidable;
∀ (x σ₀ η N_tot N_tail E_low E_high : ℝ), 1 < x → 1 / 2 < σ₀ → 0 < η → σ₀ < 1 - η → 0 ≤ N_tot → E_low ≤ N_tot * x ^ σ₀ → E_high ≤ N_tail * x ^ (1 - η) → E_low + E_high ≤ N_tot * x ^ σ₀ + N_tail * x ^ (1 - η) ∧ (N_tail ≤ N_tot * x ^ (σ₀ - (1 - η)) → E_low + E_high ≤ 2 * N_tot * x ^ σ₀)) := by
  intro x σ₀ η N_tot N_tail E_low E_high hx _hσ _hη _hlt _hN hlow hhigh
  refine ⟨by linarith, ?_⟩
  intro htail
  have hx0 : (0 : ℝ) < x := by linarith
  have hpow_nn : 0 ≤ x ^ (1 - η) := (Real.rpow_pos_of_pos hx0 _).le
  have h1 : N_tail * x ^ (1 - η) ≤ N_tot * x ^ (σ₀ - (1 - η)) * x ^ (1 - η) :=
    mul_le_mul_of_nonneg_right htail hpow_nn
  have h2 : x ^ (σ₀ - (1 - η)) * x ^ (1 - η) = x ^ σ₀ := by
    rw [← Real.rpow_add hx0]; congr 1; linarith
  rw [mul_assoc, h2] at h1
  linarith
