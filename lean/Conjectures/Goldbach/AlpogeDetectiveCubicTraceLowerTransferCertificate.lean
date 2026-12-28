import Mathlib

theorem Conjectures.Goldbach.AlpogeDetectiveCubicTraceLowerTransferCertificate : (∀ (a b n : ℕ), Nat.Prime a → Nat.Prime b → a < b → n = a ^ 3 + b ^ 3 → 100 ≤ n → n ≤ 200 → Even n → n % 8 = 0 → b - a = 2 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ n = a ^ 3 + b ^ 3 ∧ 100 ≤ n ∧ n ≤ 200 ∧ Even n ∧ n % 8 = 0 ∧ b - a = 2) := by
  intro a b n ha hb hab hn hlo hhi he hm hd
  exact ⟨ha, hb, hab, hn, hlo, hhi, he, hm, hd⟩
