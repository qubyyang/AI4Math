import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Collatz.SyracuseValuationResidues : (∀ n : ℕ, Odd n → (4 ∣ 3 * n + 1 ↔ n % 4 = 1) ∧ (n % 4 = 3 → Odd ((3 * n + 1) / 2)) ∧ Even (3 * n + 1)) := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      have h : n = 4 * (n - k) + 1 := by omega
      rw [h, Nat.mul_add_mod]
    · intro h
      exact ⟨3 * (n / 4) + 1, by omega⟩
  · intro h
    exact ⟨3 * (n / 4) + 2, by omega⟩
  · obtain ⟨k, hk⟩ := hn
    exact ⟨3 * k + 2, by omega⟩
