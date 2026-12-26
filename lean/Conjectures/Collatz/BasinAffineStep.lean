import Mathlib

theorem Conjectures.Collatz.BasinAffineStep : (by
  classical
  exact (∀ (f : ℕ → ℝ) (X M : ℕ) (u v ε : ℝ), f 0 = 0 → 0 < M → M ≤ X → 0 ≤ ε → (∀ y : ℕ, y ≤ 2 * X → |f y - (u * y + v)| ≤ ε * M) → |(f (X + M) - f X) / M - f (2 * X) / (2 * (X : ℝ))| ≤ 3 * ε)) := by
  intro f X M u v ε hf hM hMX hε h
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hmx : (M : ℝ) ≤ X := by exact_mod_cast hMX
  have hx : (0 : ℝ) < X := hm.trans_le hmx
  have hden : 0 < 2 * (X : ℝ) := by positivity
  have herr := mul_le_mul_of_nonneg_left hmx hε
  have hstart := abs_le.mp (h X (by omega))
  have hend := abs_le.mp (h (X + M) (by omega))
  push_cast at hend
  have hzero := abs_le.mp (h 0 (Nat.zero_le _))
  simp only [hf, Nat.cast_zero, mul_zero, zero_add] at hzero
  have hfull := abs_le.mp (h (2 * X) le_rfl)
  push_cast at hfull
  have step_lo : u - 2 * ε ≤ (f (X + M) - f X) / M := by
    apply (le_div_iff₀ hm).mpr
    linarith only [hend.1, hstart.2]
  have step_hi : (f (X + M) - f X) / M ≤ u + 2 * ε := by
    apply (div_le_iff₀ hm).mpr
    linarith only [hend.2, hstart.1]
  have full_lo : u - ε ≤ f (2 * X) / (2 * (X : ℝ)) := by
    apply (le_div_iff₀ hden).mpr
    linarith only [hfull.1, hzero.2, herr]
  have full_hi : f (2 * X) / (2 * (X : ℝ)) ≤ u + ε := by
    apply (div_le_iff₀ hden).mpr
    linarith only [hfull.2, hzero.1, herr]
  apply abs_le.mpr
  constructor
  · linarith only [step_lo, full_hi]
  · linarith only [step_hi, full_lo]
