import Mathlib

theorem Conjectures.MolsTen.ShamirSecretSharingThresholdCountingBound : (∀ (n t e : ℕ), 0 < t → t ≤ n → e ≤ n - t → t ≤ n - e ∧ (t - 1) + 1 = t ∧ e + t ≤ n ∧ t - 1 < t) := by
  intro n t e ht htn het
  have h₁ : e + t ≤ n := by omega
  have h₂ : t ≤ n - e := by omega
  have h₃ : t - 1 + 1 = t := by omega
  have h₄ : t - 1 < t := by omega
  exact ⟨h₂, h₃, h₁, h₄⟩
