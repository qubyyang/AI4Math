import Mathlib

theorem Conjectures.Goldbach.PythagoreanShiftSharedMarginalsCertificate : (∀ (N k a : ℕ), Even N → 4 ≤ N → 1 ≤ k → 30 ∣ k → N ≤ 3 * a → 3 * a ≤ 2 * N → 32 * k ^ 2 + 2 ≤ a → a + 18 * k ^ 2 + 2 ≤ N → Nat.Prime (a - 32 * k ^ 2) → Nat.Prime (N - a - 18 * k ^ 2) → (1 : ℝ) / 3 ≤ (a : ℝ) / (N : ℝ) ∧ (a : ℝ) / (N : ℝ) ≤ 2 / 3 ∧ 32 * k ^ 2 < a ∧ a + 18 * k ^ 2 < N ∧ Nat.Prime (a - 32 * k ^ 2) ∧ Nat.Prime (N - a - 18 * k ^ 2) ∧ 30 ∣ k ∧ 0 < k ∧ a ≤ N) := by
  intro N k a _ hN hk h30 h1 h2 ha1 ha2 hp1 hp2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨?_, ?_, by omega, by omega, hp1, hp2, h30, by omega, by omega⟩
  · rw [div_le_div_iff₀ (by norm_num) hN_pos]
    exact_mod_cast (by linarith : 1 * N ≤ a * 3)
  · rw [div_le_div_iff₀ hN_pos (by norm_num)]
    exact_mod_cast (by linarith : a * 3 ≤ 2 * N)
