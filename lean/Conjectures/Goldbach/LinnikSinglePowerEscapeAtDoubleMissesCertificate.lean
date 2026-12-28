import Mathlib

theorem Conjectures.Goldbach.LinnikSinglePowerEscapeAtDoubleMissesCertificate : (∀ (T N e c d : ℕ), T ≤ N → Even N → 3 ≤ e → e ≤ max 3 (Nat.log 2 N / 2) → 2 ^ e < N → c ≤ 4 * d → d ≤ c → T ≤ N ∧ Even N ∧ 3 ≤ e ∧ e ≤ max 3 (Nat.log 2 N / 2) ∧ 2 ^ e < N ∧ c ≤ 4 * d ∧ d ≤ c ∧ N + 2 < N + 4 ∧ T + 2 ≤ N + 4) := by
  intro T N e c d hT hN he hle hpow hc hd
  exact ⟨hT, hN, he, hle, hpow, hc, hd, by omega, by omega⟩
