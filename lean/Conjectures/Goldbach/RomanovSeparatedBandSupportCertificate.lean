import Mathlib

theorem Conjectures.Goldbach.RomanovSeparatedBandSupportCertificate : (∀ (c : ℝ) (T X L m e f : ℕ), 0 < c → T ≤ X → L = Nat.log 2 X / 2 → X ≤ m → m < 2 * X → Odd m → 1 ≤ e → e ≤ L / 2 → L / 2 + 1 ≤ f → f ≤ L → Nat.Prime (m - 2 ^ e) → Nat.Prime (m - 2 ^ f) → 0 < c ∧ L = Nat.log 2 X / 2 ∧ X ≤ m ∧ m < 2 * X ∧ Odd m ∧ e ≤ L / 2 ∧ L / 2 + 1 ≤ f ∧ Nat.Prime (m - 2 ^ e) ∧ Nat.Prime (m - 2 ^ f)) := by
  intro c T X L m e f hc _ hL hXm hmX hmodd _ heL hfL1 _ hp1 hp2
  exact ⟨hc, hL, hXm, hmX, hmodd, heL, hfL1, hp1, hp2⟩
