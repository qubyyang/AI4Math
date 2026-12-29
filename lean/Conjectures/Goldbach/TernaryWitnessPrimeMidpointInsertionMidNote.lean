import Mathlib

theorem Conjectures.Goldbach.TernaryWitnessPrimeMidpointInsertionMidNote : (∀ (w x : ℕ), (5 * w + 6 * x = 209881 ∧ w > 18930 ∧ Nat.Prime x ∧ x % 67 = 26 ∧ Nat.Prime w ∧ x - w = 90 ∧ (7 * w + 9 * x) % 53 = 26) → ((7 * w + 9 * x) % 53 = 26 ∧ x - w = 90 ∧ w > 18930 ∧ Nat.Prime w ∧ 5 * w + 6 * x = 209881) ∧ (Nat.Prime x ∧ x % 67 = 26)) := by
  rintro w x ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨⟨h7, h6, h2, h5, h1⟩, h3, h4⟩
