import Mathlib

theorem Conjectures.Goldbach.LiLiuWindowSignedObstructionCertificate : (∀ (j N : ℕ) (σ U main neg negTail hpm pos : ℝ), 3 ≤ j → 4 ∣ N → Real.exp 10 < (N : ℝ) → 0 < σ → 0 < U → main / 4 ≤ negTail → main + neg - hpm - (Real.log 2 ^ 2 / (2 * (N : ℝ))) ≤ pos → 1 / ((j : ℝ) + 1) < 1 / (j : ℝ) ∧ 1 / (j : ℝ) ≤ 1 / 3 ∧ 0 < (Real.log 2 ^ 2 / (2 * (N : ℝ))) ∧ 0 < σ / (8 * U) ∧ main / 4 ≤ negTail ∧ main + neg - hpm - (Real.log 2 ^ 2 / (2 * (N : ℝ))) ≤ pos ∧ Even N ∧ 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 / 4) := by
  intro j N σ U main neg negTail hpm pos hj h4 hN hσ hU hneg hpos
  have hj' : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos 10) hN
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, hneg, hpos, ?_, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hj_pos (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) hj'
  · positivity
  · positivity
  · obtain ⟨k, rfl⟩ := h4
    exact ⟨2 * k, by ring⟩
  · positivity
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
