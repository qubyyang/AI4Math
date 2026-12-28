import Mathlib

theorem Conjectures.Goldbach.BinaryShiftSharedExponentCertificate : (∀ (N n e : ℕ), N ≤ n → Even n → 2 ≤ e → 4 ≤ 2 ^ e → 2 ^ e ≤ n → (2 ^ e) ^ 2 ≤ n → n - 2 ^ e ≤ n → n + 2 - 2 ^ e ≤ n + 2 → N ≤ n ∧ Even n ∧ 2 ≤ e ∧ 4 ≤ 2 ^ e ∧ 2 ^ e ≤ n ∧ (2 ^ e) ^ 2 ≤ n ∧ n - 2 ^ e ≤ n ∧ n + 2 - 2 ^ e ≤ n + 2 ∧ 2 ^ e + 2 ≤ n + 2) := by
  intro N n e h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  omega
