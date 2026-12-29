import Mathlib

theorem Conjectures.Goldbach.TmGoldbach15BlankSearchSingletonList : (∀ (j k : ℕ), j > 23619 → Nat.Prime j → (29 * j + 3 * k) % 179 = 132 → 31 * j - 16 * k = 353691 → Nat.Prime k → k - j = 84 → k % 197 = 113 → (j ∈ [j]) ∧ 31 * j - 16 * k = 353691 ∧ Nat.Prime k ∧ j > 23619 ∧ (29 * j + 3 * k) % 179 = 132 ∧ k - j = 84 ∧ k % 197 = 113) := by
  intro j k hj _ hmod heq hk hdiff hrem
  exact ⟨List.mem_singleton.mpr rfl, heq, hk, hj, hmod, hdiff, hrem⟩
