import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthConreyKvMajorArcErrorDomination : (letI := Classical.propDecidable;
∀ (x L c A C₁ C₂ E₁ E₂ : ℝ), 0 < x → 1 < L → 0 < c → 0 < A → 0 < C₁ → 0 < C₂ → E₁ ≤ C₁ * x * Real.exp (-c * (L ^ ((3 : ℝ) / 5) * (Real.log L) ^ (-(1 : ℝ) / 5))) → E₂ ≤ C₂ * x / L ^ A → A * Real.log L + Real.log (C₁ / C₂) ≤ c * L ^ ((1 : ℝ) / 2) → E₁ ≤ C₂ * x / L ^ A ∧ E₁ + E₂ ≤ 2 * C₂ * x / L ^ A) := by
  intro x L c A C₁ C₂ E₁ E₂ hx hL hc _ hC₁ hC₂ hE₁ hE₂ hdom
  have hL_pos : 0 < L := by linarith
  set u : ℝ := Real.log L
  have hu_pos : 0 < u := Real.log_pos hL
  -- Step 1: u^2 ≤ L via 4-term Taylor lower bound for exp(u)
  have hu2_le_L : u ^ (2 : ℝ) ≤ L := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hexp_u : Real.exp u = L := Real.exp_log hL_pos
    rw [hexp_u] at hsum
    have hpoly : u ^ 2 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
      have hsq : 0 ≤ u * (u - 3 / 2) ^ 2 := mul_nonneg hu_pos.le (sq_nonneg _)
      nlinarith
    have hpow : u ^ (2 : ℝ) = u ^ (2 : ℕ) := Real.rpow_natCast u 2
    rw [hpow]
    linarith
  -- Step 2: L^(1/2) ≤ L^(3/5) * u^(-1/5)
  have hrpow_le : L ^ ((1 : ℝ) / 2) ≤ L ^ ((3 : ℝ) / 5) * u ^ (-(1 : ℝ) / 5) := by
    have h10 : (u ^ (2 : ℝ)) ^ ((1 : ℝ) / 10) ≤ L ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hu2_le_L (by norm_num)
    rw [← Real.rpow_mul hu_pos.le] at h10
    have h210 : (2 : ℝ) * ((1 : ℝ) / 10) = (1 : ℝ) / 5 := by norm_num
    rw [h210] at h10
    have hmul := mul_le_mul_of_nonneg_left h10
      (mul_nonneg (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 2))
        (Real.rpow_nonneg hu_pos.le (-(1 : ℝ) / 5)))
    have hLHS : L ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 5) * u ^ ((1 : ℝ) / 5) = L ^ ((1 : ℝ) / 2) := by
      rw [mul_assoc, ← Real.rpow_add hu_pos]
      norm_num
    have hRHS : L ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 5) * L ^ ((1 : ℝ) / 10) =
        L ^ ((3 : ℝ) / 5) * u ^ (-(1 : ℝ) / 5) := by
      rw [mul_right_comm, ← Real.rpow_add hL_pos]
      congr 2; norm_num
    linarith
  -- Step 3: Exponent comparison and exp evaluation
  have hexp_le :
      Real.exp (-c * (L ^ ((3 : ℝ) / 5) * u ^ (-(1 : ℝ) / 5))) ≤
      (C₂ / C₁) * (L ^ A)⁻¹ := by
    have harg : -c * (L ^ ((3 : ℝ) / 5) * u ^ (-(1 : ℝ) / 5)) ≤
        -(A * u + Real.log (C₁ / C₂)) := by nlinarith
    have h1 := Real.exp_le_exp.2 harg
    have h2 : Real.exp (-(A * u + Real.log (C₁ / C₂))) = (C₂ / C₁) * (L ^ A)⁻¹ := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos hC₁ hC₂)]
      have hLA : Real.exp (A * u) = L ^ A := by
        rw [Real.rpow_def_of_pos hL_pos, mul_comm]
      rw [hLA, inv_div, mul_comm]
    linarith
  -- Step 4: Conclude E₁ ≤ C₂ * x / L^A and E₁ + E₂ ≤ 2 * C₂ * x / L^A
  have hE1_bound : E₁ ≤ C₂ * x / L ^ A := by
    have h1 : C₁ * x * Real.exp (-c * (L ^ ((3 : ℝ) / 5) * u ^ (-(1 : ℝ) / 5))) ≤
        C₁ * x * ((C₂ / C₁) * (L ^ A)⁻¹) :=
      mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC₁.le hx.le)
    have h2 : C₁ * x * ((C₂ / C₁) * (L ^ A)⁻¹) = C₂ * x / L ^ A := by
      rw [div_eq_mul_inv]
      field_simp [hC₁.ne']
    linarith
  refine ⟨hE1_bound, ?_⟩
  have h2 : C₂ * x / L ^ A + C₂ * x / L ^ A = 2 * C₂ * x / L ^ A := by ring
  linarith
