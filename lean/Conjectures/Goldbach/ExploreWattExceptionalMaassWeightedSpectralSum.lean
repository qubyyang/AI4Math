import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreWattExceptionalMaassWeightedSpectralSum : (letI := Classical.propDecidable;
∀ (J : Finset ℕ) (a θ : ℕ → ℝ) (T θ₀ : ℝ),
  2 ≤ T → 0 ≤ θ₀ → θ₀ ≤ ((7 : ℝ) / 64) →
  (∀ j ∈ J, 0 ≤ a j ∧ 0 ≤ θ j ∧ θ j ≤ θ₀) →
  ((∑ j ∈ J, a j * (T ^ (2 * θ j))) ≤ (T ^ (2 * θ₀)) * (∑ j ∈ J, a j)) ∧
  ((T ^ (2 * θ₀)) * (∑ j ∈ J, a j) ≤ (T ^ ((7 : ℝ) / 32)) * (∑ j ∈ J, a j))) := by
  intro J a θ T θ₀ hT _hθ₀0 hθ₀1 hJ
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hsum_nn : 0 ≤ ∑ j ∈ J, a j := Finset.sum_nonneg fun j hj => (hJ j hj).1
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hpow : T ^ (2 * θ j) ≤ T ^ (2 * θ₀) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [(hJ j hj).2.2])
    have := mul_le_mul_of_nonneg_left hpow (hJ j hj).1
    linarith [mul_comm (a j) (T ^ (2 * θ₀))]
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) hsum_nn
