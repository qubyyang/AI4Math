import Mathlib

theorem Conjectures.Collatz.SyracuseThirtySevenClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 37 → Odd ((3 * (n) + 1) / 16) ∧ Odd ((3 * ((3 * (n) + 1) / 16) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 16) + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * (n) + 1) / 16) + 1) / 2) + 1) / 2) + 1 ∧ (3 * ((3 * ((3 * ((3 * (n) + 1) / 16) + 1) / 2) + 1) / 2) + 1) / 4 < n) ∧ (n % 256 = 165 → Odd ((3 * (n) + 1) / 16) ∧ Odd ((3 * ((3 * (n) + 1) / 16) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 16) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 16) + 1) / 2) + 1) / 2) + 1) / 2) ∧ ((3 * ((3 * ((3 * ((3 * (n) + 1) / 16) + 1) / 2) + 1) / 2) + 1) / 2) < n)) := by
  intro n _hn
  constructor
  · intro h37
    obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 37 := by
      refine ⟨n / 256, ?_⟩
      have hdm := Nat.div_add_mod n 256
      omega
    have h1 : (3 * (256 * k + 37) + 1) / 16 = 48 * k + 7 := by omega
    have h2 : (3 * (48 * k + 7) + 1) / 2 = 72 * k + 11 := by omega
    have h3 : (3 * (72 * k + 11) + 1) / 2 = 108 * k + 17 := by omega
    rw [h1, h2, h3]
    constructor
    · exact ⟨24 * k + 3, by omega⟩
    constructor
    · exact ⟨36 * k + 5, by omega⟩
    constructor
    · exact ⟨54 * k + 8, by omega⟩
    constructor
    · use 81 * k + 13
      omega
    · have h4 : (3 * (108 * k + 17) + 1) / 4 = 81 * k + 13 := by omega
      omega
  · intro h165
    obtain ⟨k, rfl⟩ : ∃ k, n = 256 * k + 165 := by
      refine ⟨n / 256, ?_⟩
      have hdm := Nat.div_add_mod n 256
      omega
    have h1 : (3 * (256 * k + 165) + 1) / 16 = 48 * k + 31 := by omega
    have h2 : (3 * (48 * k + 31) + 1) / 2 = 72 * k + 47 := by omega
    have h3 : (3 * (72 * k + 47) + 1) / 2 = 108 * k + 71 := by omega
    have h4 : (3 * (108 * k + 71) + 1) / 2 = 162 * k + 107 := by omega
    rw [h1, h2, h3, h4]
    constructor
    · exact ⟨24 * k + 15, by omega⟩
    constructor
    · exact ⟨36 * k + 23, by omega⟩
    constructor
    · exact ⟨54 * k + 35, by omega⟩
    constructor
    · exact ⟨81 * k + 53, by omega⟩
    · omega
