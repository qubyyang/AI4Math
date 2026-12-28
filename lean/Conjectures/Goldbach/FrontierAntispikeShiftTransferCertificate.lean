import Mathlib

theorem Conjectures.Goldbach.FrontierAntispikeShiftTransferCertificate : (∀ (n q a : ℕ) (t e η : ℝ), 0 < e → 0 < η → 0 < n → Even n → 1 ≤ q → q ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ → a ≤ q → Nat.Coprime a q → |t - (a : ℝ) / (q : ℝ)| ≤ (((256 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * (Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))) → 0 < e / 2 ∧ 0 < η ∧ Even n ∧ 1 ≤ q ∧ q ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ∧ (a : ℝ) / (q : ℝ) ≤ 1 ∧ 0 ≤ (((256 * ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ * (Nat.log 2 (n + 2)) ^ 2 : ℕ) : ℝ) / ((q : ℝ) * (n : ℝ))) ∧ (0 : ℝ) ≤ ((e / 2) * (n : ℝ)) ^ 2) := by
  intro n q a t e η he hη hn heven hq1 hq2 haq hcop hdist
  refine ⟨by linarith, hη, heven, hq1, hq2, ?_, by positivity, by positivity⟩
  exact div_le_one_of_le₀ (by exact_mod_cast haq) (by positivity)
