import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

private lemma nat_mul_pred_lt_two_pow (k : ℕ) (hk : 6 ≤ k) : k * (k - 1) < 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 6 := ⟨k - 6, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + 6 - 1) = 2 * 2 ^ (m + 6 - 1) := by
      have hidx : m + 1 + 6 - 1 = (m + 6 - 1) + 1 := by omega
      rw [hidx, pow_succ']
    have hstep : (m + 1 + 6) * (m + 1 + 6 - 1) ≤ 2 * ((m + 6) * (m + 6 - 1)) := by
      have h1 : m + 1 + 6 - 1 = m + 6 := by omega
      have h2 : m + 6 - 1 = m + 5 := by omega
      rw [h1, h2]
      nlinarith
    omega

theorem Conjectures.Goldbach.ExploreWeylVsBdgMinorArcSavingCrossover : (letI := Classical.propDecidable;
((1 : ℝ) / ((2 : ℝ) ^ (2 - 1)) = 1 / ((2 : ℝ) * (2 - 1))) ∧ ((1 : ℝ) / ((3 : ℝ) * (3 - 1)) < 1 / ((2 : ℝ) ^ (3 - 1))) ∧ ((1 : ℝ) / ((5 : ℝ) * (5 - 1)) < 1 / ((2 : ℝ) ^ (5 - 1))) ∧ (∀ k : ℕ, 6 ≤ k → k * (k - 1) < 2 ^ (k - 1) ∧ (1 : ℝ) / ((2 : ℝ) ^ (k - 1)) < 1 / ((k : ℝ) * ((k : ℝ) - 1)))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro k hk
  have hnat : k * (k - 1) < 2 ^ (k - 1) := nat_mul_pred_lt_two_pow k hk
  refine ⟨hnat, ?_⟩
  have hreal : (k : ℝ) * ((k : ℝ) - 1) < (2 : ℝ) ^ (k - 1) := by
    have hcast : ((k * (k - 1) : ℕ) : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
    simpa [Nat.cast_mul, hsub, Nat.cast_pow] using hcast
  have hpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
    have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  exact one_div_lt_one_div_of_lt hpos hreal
