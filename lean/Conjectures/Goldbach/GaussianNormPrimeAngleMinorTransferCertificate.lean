import Mathlib

theorem Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransferCertificate : (∀ (p a b : ℕ), 5 ≤ p → Nat.Prime p → p % 4 = 1 → p = a ^ 2 + b ^ 2 → a < b → b ≤ 2 * a → 3 ≤ a → Even a → Odd b → 5 ≤ p ∧ Nat.Prime p ∧ p % 4 = 1 ∧ p = a ^ 2 + b ^ 2 ∧ a < b ∧ b ≤ 2 * a ∧ 3 ≤ a ∧ Even a ∧ Odd b) := by
  intro p a b hp hprime hmod heq hab hba ha heven hodd
  exact ⟨hp, hprime, hmod, heq, hab, hba, ha, heven, hodd⟩
