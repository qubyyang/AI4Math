import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreOfflineZeroFractionSymmetryPairingBound : (letI := Classical.propDecidable;
∀ (N N₀ N_lt N_gt κ₀ : ℝ), 0 < N → 0 ≤ κ₀ → κ₀ ≤ 1 → N = N₀ + N_lt + N_gt → N_lt = N_gt → κ₀ * N ≤ N₀ → N_gt ≤ ((1 - κ₀) / 2) * N ∧ (κ₀ = 2 / 5 → N_gt ≤ (3 / 10) * N) ∧ (κ₀ = 5 / 12 → N_gt ≤ (7 / 24) * N)) := by
  intro N N₀ N_lt N_gt κ₀ _hN _hκ0 _hκ1 hsum hsym hN₀
  refine ⟨by linarith, ?_, ?_⟩
  · intro h; subst h; linarith
  · intro h; subst h; linarith
