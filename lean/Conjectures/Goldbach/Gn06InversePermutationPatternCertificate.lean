import Mathlib

theorem Conjectures.Goldbach.Gn06InversePermutationPatternCertificate : (∀ (g h : ℕ), (g % 17 = 6 ∧ g < h ∧ h % 43 = 2 ∧ Nat.Prime g ∧ g + h = 23546 ∧ Nat.Prime h ∧ g > 11700 ∧ h - g = 108 ∧ g % 31 = 1) → Nat.Prime h ∧ h % 43 = 2 ∧ h - g = 108 ∧ g % 17 = 6 ∧ Nat.Prime g ∧ g % 31 = 1 ∧ g < h ∧ g > 11700 ∧ g + h = 23546) := by
  rintro g h ⟨a, b, c, d, e, f, i, j, k⟩
  exact ⟨f, c, j, a, d, k, b, i, e⟩
