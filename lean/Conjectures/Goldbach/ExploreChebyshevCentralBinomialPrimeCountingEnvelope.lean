import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreChebyshevCentralBinomialPrimeCountingEnvelope : (letI := Classical.propDecidable;
∀ n : ℕ, 1 ≤ n → ((4 : ℝ) ^ n / (2 * (n : ℝ) + 1) ≤ (Nat.choose (2 * n) n : ℝ) ∧ (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n) ∧ ((n : ℝ) * Real.log 4 - Real.log (2 * (n : ℝ) + 1) ≤ Real.log (Nat.choose (2 * n) n : ℝ) ∧ Real.log (Nat.choose (2 * n) n : ℝ) ≤ (n : ℝ) * Real.log 4)) := by
  intro n _hn
  have hlow_nat : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  have hup_nat : Nat.choose (2 * n) n ≤ 4 ^ n := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact Nat.centralBinom_le_four_pow n
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hlow_real : (4 : ℝ) ^ n / (2 * (n : ℝ) + 1) ≤ (Nat.choose (2 * n) n : ℝ) := by
    rw [div_le_iff₀' hden_pos]
    exact_mod_cast hlow_nat
  have hup_real : (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast hup_nat
  have hpos_div : (0 : ℝ) < (4 : ℝ) ^ n / (2 * (n : ℝ) + 1) := by positivity
  have hpos_choose : (0 : ℝ) < (Nat.choose (2 * n) n : ℝ) := lt_of_lt_of_le hpos_div hlow_real
  refine ⟨⟨hlow_real, hup_real⟩, ⟨?_, ?_⟩⟩
  · have hlog := Real.log_le_log hpos_div hlow_real
    rw [Real.log_div (by positivity) hden_pos.ne', Real.log_pow] at hlog
    exact hlog
  · have hlog := Real.log_le_log hpos_choose hup_real
    rw [Real.log_pow] at hlog
    exact hlog
