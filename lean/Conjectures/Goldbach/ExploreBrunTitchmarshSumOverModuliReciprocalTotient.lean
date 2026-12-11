import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreBrunTitchmarshSumOverModuliReciprocalTotient : (letI := Classical.propDecidable;
∀ (Q : Finset ℕ) (f : ℕ → ℝ) (C x δ : ℝ), 0 < C → 1 < x → 0 < δ → (∀ q ∈ Q, 1 ≤ q) → (∀ q ∈ Q, f q ≤ C * x / ((Nat.totient q : ℝ) * Real.log x)) → Finset.sum Q f ≤ (C * x / Real.log x) * Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ∧ Finset.sum Q (fun q => 1 / (q : ℝ)) ≤ Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ∧ ((∀ q ∈ Q, δ * (q : ℝ) ≤ (Nat.totient q : ℝ)) → Finset.sum Q f ≤ (C * x / (δ * Real.log x)) * Finset.sum Q (fun q => 1 / (q : ℝ)))) := by
  intro Q f C x δ hC hx hδ hQ hf
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hpart1 : Finset.sum Q f ≤ (C * x / Real.log x) * Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have h1 := hf q hq
    have hEq : C * x / ((Nat.totient q : ℝ) * Real.log x) =
        C * x / Real.log x * (1 / (Nat.totient q : ℝ)) := by ring
    linarith
  have hpart2 : Finset.sum Q (fun q => 1 / (q : ℝ)) ≤ Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : 0 < q := hQ q hq
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.2 (Nat.totient_pos.2 hq_pos)
    have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (Nat.totient_le q)
    exact one_div_le_one_div_of_le hphi_pos hphi_le
  refine ⟨hpart1, hpart2, fun hlow => ?_⟩
  have hsum_inv : Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ≤
      (1 / δ) * Finset.sum Q (fun q => 1 / (q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (hQ q hq)
    have h1 : 1 / (Nat.totient q : ℝ) ≤ 1 / (δ * (q : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hδ hq_pos) (hlow q hq)
    have hEq : 1 / (δ * (q : ℝ)) = 1 / δ * (1 / (q : ℝ)) := by ring
    linarith
  have hcoeff_nn : 0 ≤ C * x / Real.log x := by positivity
  have hmul : (C * x / Real.log x) * Finset.sum Q (fun q => 1 / (Nat.totient q : ℝ)) ≤
      (C * x / Real.log x) * ((1 / δ) * Finset.sum Q (fun q => 1 / (q : ℝ))) :=
    mul_le_mul_of_nonneg_left hsum_inv hcoeff_nn
  have hEq : (C * x / Real.log x) * ((1 / δ) * Finset.sum Q (fun q => 1 / (q : ℝ))) =
      (C * x / (δ * Real.log x)) * Finset.sum Q (fun q => 1 / (q : ℝ)) := by ring
  linarith
