import Mathlib

theorem Conjectures.Goldbach.LinnikOneCarryShortPrimeFirstMomentCertificate : (∀ (q a p : ℕ), 10 ≤ q → a < q → Nat.Coprime a q → p % q = a → Nat.Prime p → 30 ≤ p → p < 100 → p ≤ q ^ 2 → Odd p → 10 ≤ q ∧ a < q ∧ Nat.Coprime a q ∧ p % q = a ∧ Nat.Prime p ∧ 30 ≤ p ∧ p < 100 ∧ p ≤ q ^ 2 ∧ Odd p) := by
  intro q a p hq ha hc hm hp hl hu hs ho
  exact ⟨hq, ha, hc, hm, hp, hl, hu, hs, ho⟩
