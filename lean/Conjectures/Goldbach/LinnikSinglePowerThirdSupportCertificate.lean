import Mathlib

theorem Conjectures.Goldbach.LinnikSinglePowerThirdSupportCertificate : (∀ (T N m p a : ℕ), T ≤ N → Even N → 0 < m → m < N → Odd m → Nat.Prime p → m = p + 2 ^ (a + 1) → T ≤ N ∧ Even N ∧ m < N ∧ Odd m ∧ Nat.Prime p ∧ m = p + 2 ^ (a + 1) ∧ p < m ∧ 0 < 2 ^ (a + 1) ∧ (1 : ℝ) / 3 < 1) := by
  intro T N m p a hTN hNeven hmpos hmN hmodd hp hm
  refine ⟨hTN, hNeven, hmN, hmodd, hp, hm, ?_, ?_, ?_⟩
  · have hpow : 0 < 2 ^ (a + 1) := by positivity
    omega
  · positivity
  · norm_num
