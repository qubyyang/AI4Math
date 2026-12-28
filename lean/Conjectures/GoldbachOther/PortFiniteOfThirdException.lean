import Mathlib

theorem Conjectures.GoldbachOther.PortFiniteOfThirdException : (by
  classical
  exact
    (∀ n : ℕ, Odd n → 1 < n → ¬ Nat.Prime n → n ≠ 5777 → n ≠ 5993 → (∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2)) →
    (∃ B : ℕ, ∀ n : ℕ, B < n → Odd n → 1 < n → ¬ Nat.Prime n → (∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2))) := by
  intro h
  refine ⟨5993, ?_⟩
  intro n hn hodd hgt hnp
  exact h n hodd hgt hnp (by omega) (by omega)
