import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthB49DeligneHeckeSatakeNormalizedBound : (letI := Classical.propDecidable;
∀ (p : ℕ) (tau_p : ℝ),
  Nat.Prime p → |tau_p| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) →
  let lam : ℝ := tau_p / (p : ℝ) ^ ((11 : ℝ) / 2);
  let lam2 : ℝ := lam ^ 2 - 1;
  (|lam| ≤ 2) ∧ (lam ^ 2 ≤ 4) ∧ (-1 ≤ lam2) ∧ (lam2 ≤ 3) ∧ (|lam2| ≤ 3)) := by
  intro p tau_p hp htau lam lam2
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpowpos : 0 < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos hppos _
  have hlam : |lam| ≤ 2 := by
    dsimp only [lam]
    rw [abs_div, abs_of_pos hpowpos, div_le_iff₀ hpowpos]
    exact htau
  have hlam2 : lam ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg lam) hlam 2
    rw [sq_abs] at h
    linarith
  have hnn : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hge : -1 ≤ lam2 := by dsimp only [lam2]; linarith
  have hle : lam2 ≤ 3 := by dsimp only [lam2]; linarith
  have habs : |lam2| ≤ 3 := abs_le.mpr ⟨by linarith, hle⟩
  exact ⟨hlam, hlam2, hge, hle, habs⟩
