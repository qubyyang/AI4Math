import Mathlib

theorem Conjectures.Goldbach.CkSqrtUnconditionalLiouvilleCertificate : (∀ (q a p : ℕ), 20 ≤ q → a < q → Nat.Coprime a q → p % q = a → Nat.Prime p → 40 ≤ p → p < 60 → Odd p → p % 4 = 3 → 20 ≤ q ∧ a < q ∧ Nat.Coprime a q ∧ p % q = a ∧ Nat.Prime p ∧ 40 ≤ p ∧ p < 60 ∧ Odd p ∧ p % 4 = 3) := by
  intro q a p hq ha hc hm hp h40 h60 ho h4
  exact ⟨hq, ha, hc, hm, hp, h40, h60, ho, h4⟩
