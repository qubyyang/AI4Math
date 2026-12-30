import Mathlib

theorem Conjectures.Goldbach.Gn24BistableWallNarcissus : (∀ (m n : ℕ), (Nat.Prime m ∧ 155 * m - 133 * n = 829322 ∧ (67 * m + 60 * n) % 313 = 61 ∧ m ≠ n ∧ m % 577 = 485 ∧ n - m = 144 ∧ Nat.Prime n) → (Nat.Prime m ∧ Nat.Prime n ∧ n - m = 144) ∧ (m ≠ n ∧ 155 * m - 133 * n = 829322 ∧ m % 577 = 485 ∧ (67 * m + 60 * n) % 313 = 61)) := by
  intro m n h
  rcases h with ⟨hm, hEq, hMod, hNe, hRem, hDiff, hn⟩
  exact ⟨⟨hm, hn, hDiff⟩, ⟨hNe, hEq, hRem, hMod⟩⟩
