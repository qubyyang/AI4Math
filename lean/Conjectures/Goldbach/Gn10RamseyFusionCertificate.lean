import Mathlib

theorem Conjectures.Goldbach.Gn10RamseyFusionCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 14 → c - b = 16 → Nat.Prime a → Nat.Prime c → Odd b → a + b + c = 257 → a % 7 = 1 → a < b ∧ b < c ∧ b - a = 14 ∧ c - b = 16 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd b ∧ a + b + c = 257 ∧ a % 7 = 1) := by
  intro a b c hab hbc h₁ h₂ ha hc hb hs hm
  exact ⟨hab, hbc, h₁, h₂, ha, hc, hb, hs, hm⟩
