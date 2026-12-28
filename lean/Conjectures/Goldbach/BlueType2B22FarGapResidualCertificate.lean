import Mathlib

theorem Conjectures.Goldbach.BlueType2B22FarGapResidualCertificate : (∀ (n q a B H : ℕ) (ε : ℝ), 64 ≤ n → Even n → 1 ≤ q → q ≤ B → B ≤ n → a ≤ q → Nat.Coprime a q → 0 < ε → H = 256 * B * (Nat.log 2 (n + 2)) ^ 2 → (a : ℝ) / (q : ℝ) ≤ 1 ∧ 0 ≤ (H : ℝ) / ((q : ℝ) * (n : ℝ)) ∧ 0 < ε * (n : ℝ) ∧ q ≤ n ∧ a ≤ n ∧ 256 * B ≤ H ∧ 0 < (n : ℝ) ^ (2 / 5 : ℝ) ∧ Even n ∧ 1 ≤ Nat.log 2 (n + 2)) := by
  intro n q a B H ε hn heven hq1 hqB hBn haq hcop hε hH
  have hlog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine ⟨?_, by positivity, by positivity, by omega, by omega, ?_, Real.rpow_pos_of_pos hn_pos _, heven, hlog⟩
  · exact (div_le_one hq_pos).mpr (by exact_mod_cast haq)
  · rw [hH]
    have hlog2 : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := by nlinarith
    nlinarith
