import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthHardyLittlewoodSecondMomentMellinTail : (letI := Classical.propDecidable;
∀ (C_HL T₀ : ℝ) (K : ℕ), 0 < C_HL → 2 ≤ T₀ → 1 ≤ K → Finset.sum (Finset.range K) (fun j => 2 * C_HL * Real.log ((2 : ℝ) ^ (j + 1) * T₀) / ((2 : ℝ) ^ j * T₀)) ≤ 4 * C_HL * Real.log (4 * T₀) / T₀) := by
  intro C_HL T₀ K hC hT₀ _
  have hT₀pos : 0 < T₀ := by linarith
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ j = 2 - 2 / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hageom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (j : ℝ) / (2 : ℝ) ^ j =
      2 - (2 * (n : ℝ) + 2) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  have hsum1 : ∑ j ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 := by
    rw [hgeom K]
    have hnn : 0 ≤ 2 / (2 : ℝ) ^ K := by positivity
    linarith
  have hsum2 : ∑ j ∈ Finset.range K, (j : ℝ) / (2 : ℝ) ^ j ≤ 2 := by
    rw [hageom K]
    have hnn : 0 ≤ (2 * (K : ℝ) + 2) / (2 : ℝ) ^ K := by positivity
    linarith
  have hterm : ∀ j : ℕ,
      2 * C_HL * Real.log ((2 : ℝ) ^ (j + 1) * T₀) / ((2 : ℝ) ^ j * T₀) =
        (2 * C_HL / T₀) *
          (Real.log (2 * T₀) * ((1 : ℝ) / (2 : ℝ) ^ j) +
           Real.log 2 * ((j : ℝ) / (2 : ℝ) ^ j)) := by
    intro j
    have hlog : Real.log ((2 : ℝ) ^ (j + 1) * T₀) = Real.log (2 * T₀) + (j : ℝ) * Real.log 2 := by
      have heq : (2 : ℝ) ^ (j + 1) * T₀ = (2 * T₀) * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [hlog]
    ring
  have hexpand :
      (∑ j ∈ Finset.range K, 2 * C_HL * Real.log ((2 : ℝ) ^ (j + 1) * T₀) / ((2 : ℝ) ^ j * T₀)) =
        (2 * C_HL / T₀) *
          (Real.log (2 * T₀) * (∑ j ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ j) +
           Real.log 2 * (∑ j ∈ Finset.range K, (j : ℝ) / (2 : ℝ) ^ j)) := by
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand]
  have hlog2T : 0 ≤ Real.log (2 * T₀) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hcoef : 0 ≤ 2 * C_HL / T₀ := by positivity
  have hinner :
      Real.log (2 * T₀) * (∑ j ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ j) +
      Real.log 2 * (∑ j ∈ Finset.range K, (j : ℝ) / (2 : ℝ) ^ j) ≤
        2 * Real.log (4 * T₀) := by
    have hlog4 : Real.log (4 * T₀) = Real.log (2 * T₀) + Real.log 2 := by
      rw [show (4 : ℝ) * T₀ = (2 * T₀) * 2 by ring, Real.log_mul (by positivity) (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left hsum1 hlog2T
    have h2 := mul_le_mul_of_nonneg_left hsum2 hlog2
    linarith
  have hbound := mul_le_mul_of_nonneg_left hinner hcoef
  refine hbound.trans_eq ?_
  ring
