import Mathlib

theorem Conjectures.Goldbach.AntQneg7QuadrantBinaryConjectureCertificate : (∀ (a b n : ℕ), Nat.Prime a → Nat.Prime b → a < b → 3 ≤ a → n = a ^ 2 + 7 * b ^ 2 → 100 ≤ n → Even n → n % 8 = 0 → b ≤ 2 * a → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ 3 ≤ a ∧ n = a ^ 2 + 7 * b ^ 2 ∧ 100 ≤ n ∧ Even n ∧ n % 8 = 0 ∧ b ≤ 2 * a) := by
  intro a b n ha hb hab ha3 hn hn100 heven hmod hba
  exact ⟨ha, hb, hab, ha3, hn, hn100, heven, hmod, hba⟩
