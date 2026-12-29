import Mathlib

theorem Conjectures.Goldbach.LiuSmoothBformWeightedNote : (∀ (v w : ℕ), (Nat.Prime v ∧ Nat.Prime w ∧ w - v = 94 ∧ v > 21150 ∧ w % 101 = 30 ∧ (13 * v + 3 * w) % 79 = 60 ∧ 7 * v + 18 * w = 532867) → ((13 * v + 3 * w) % 79 = 60 ∧ Nat.Prime v ∧ 7 * v + 18 * w = 532867 ∧ w - v = 94) ∧ (Nat.Prime w ∧ w % 101 = 30 ∧ v > 21150)) := by
  rintro v w ⟨hv, hw, hd, hgt, hm, hr, he⟩
  exact ⟨⟨hr, hv, he, hd⟩, ⟨hw, hm, hgt⟩⟩
