import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.SynthFouvryIwaniec9over17Tau3SieveRemainderBound : (letI := Classical.propDecidable;
∀ (X Q_max : ℕ) (A C₁ C₂ : ℝ) (lam E : ℕ → ℝ),
  16 ≤ X → 1 ≤ Q_max → 0 < A → 0 ≤ C₁ → 0 ≤ C₂ →
  (∀ q ∈ Finset.Icc 1 Q_max, |lam q| ≤ (∑ d ∈ q.divisors, (d.divisors.card : ℝ))) →
  (∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2) ≤
    C₁ * (Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (8 : ℝ)) →
  (∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2) ≤
    C₂ * ((X : ℝ) ^ 2) / ((Q_max : ℝ) * ((Real.log (X : ℝ)) ^ (2 * A + 8))) →
  |∑ q ∈ Finset.Icc 1 Q_max, lam q * E q| ^ 2 ≤
    C₁ * C₂ * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-(2 * A)))) := by
  intro X Q_max A C₁ C₂ lam E hX hQ _hA hC₁ hC₂ hlam hS1 hS2
  have h1 : |∑ q ∈ Finset.Icc 1 Q_max, lam q * E q| ≤
      ∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) * |E q| := by
    calc |∑ q ∈ Finset.Icc 1 Q_max, lam q * E q|
        ≤ ∑ q ∈ Finset.Icc 1 Q_max, |lam q * E q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ Finset.Icc 1 Q_max, |lam q| * |E q| := by
          refine Finset.sum_congr rfl fun q _ => abs_mul _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) * |E q| := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact mul_le_mul_of_nonneg_right (hlam q hq) (abs_nonneg _)
  have h2 : |∑ q ∈ Finset.Icc 1 Q_max, lam q * E q| ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2) := by
    have hsq : |∑ q ∈ Finset.Icc 1 Q_max, lam q * E q| ^ 2 ≤
        (∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) * |E q|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q_max)
      (fun q => ∑ d ∈ q.divisors, (d.divisors.card : ℝ))
      (fun q => |E q|)
    have hE : (∑ q ∈ Finset.Icc 1 Q_max, |E q| ^ 2) = ∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2 :=
      Finset.sum_congr rfl fun q _ => sq_abs _
    rw [hE] at hcs
    exact le_trans hsq hcs
  have hS1_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun q _ => sq_nonneg _
  have hS2_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2 :=
    Finset.sum_nonneg fun q _ => sq_nonneg _
  have hQ_pos : (0 : ℝ) < (Q_max : ℝ) := by exact_mod_cast (show 0 < Q_max by omega)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by
    have : (1 : ℕ) < X := by omega
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  have hRHS1_nn : 0 ≤ C₁ * (Q_max : ℝ) * (Real.log (X : ℝ) ^ (8 : ℝ)) := by positivity
  have hmul :
      (∑ q ∈ Finset.Icc 1 Q_max, (∑ d ∈ q.divisors, (d.divisors.card : ℝ)) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Q_max, (E q) ^ 2) ≤
      (C₁ * (Q_max : ℝ) * (Real.log (X : ℝ) ^ (8 : ℝ))) *
        (C₂ * ((X : ℝ) ^ 2) / ((Q_max : ℝ) * (Real.log (X : ℝ) ^ (2 * A + 8)))) :=
    mul_le_mul hS1 hS2 hS2_nn hRHS1_nn
  have hEq :
      (C₁ * (Q_max : ℝ) * (Real.log (X : ℝ) ^ (8 : ℝ))) *
        (C₂ * ((X : ℝ) ^ 2) / ((Q_max : ℝ) * (Real.log (X : ℝ) ^ (2 * A + 8)))) =
      C₁ * C₂ * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-(2 * A))) := by
    have hlog8_ne : Real.log (X : ℝ) ^ (8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    have hlog2A_ne : Real.log (X : ℝ) ^ (2 * A) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    have hQ_ne : (Q_max : ℝ) ≠ 0 := hQ_pos.ne'
    rw [Real.rpow_add hlog_pos, Real.rpow_neg hlog_pos.le]
    field_simp [hQ_ne, hlog8_ne, hlog2A_ne]
  rw [hEq] at hmul
  exact le_trans h2 hmul
