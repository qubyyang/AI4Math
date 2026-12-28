import Mathlib

theorem Conjectures.ArxivProblems.EvenBandBlockingAlphaFiftyNineEightyThreeExplicit : ((∀ b d : ℕ, (1 + 3 ^ b + 3 ^ d) % 59 = 0 → b % 29 ∈ ({0, 2, 4, 5, 8, 9, 10, 11, 18, 19, 20, 21, 24, 25, 27} : Finset ℕ)) ∧ ({0, 2, 4, 5, 8, 9, 10, 11, 18, 19, 20, 21, 24, 25, 27} : Finset ℕ).card = 15 ∧ (∀ b d : ℕ, (1 + 3 ^ b + 3 ^ d) % 83 = 0 → b % 41 ∈ ({0, 4, 6, 8, 9, 12, 13, 15, 18, 19, 20, 21, 22, 23, 26, 28, 29, 32, 33, 35, 37} : Finset ℕ)) ∧ ({0, 4, 6, 8, 9, 12, 13, 15, 18, 19, 20, 21, 22, 23, 26, 28, 29, 32, 33, 35, 37} : Finset ℕ).card = 21) := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · have h59 : 3 ^ 29 % 59 = 1 := by norm_num
    have hpow59 : ∀ n : ℕ, 3 ^ n % 59 = 3 ^ (n % 29) % 59 := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 29]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h59, one_pow]
      simp
    have hfin : ∀ x ∈ Finset.range 29, ∀ y ∈ Finset.range 29,
        (1 + 3 ^ x + 3 ^ y) % 59 = 0 →
        x ∈ ({0, 2, 4, 5, 8, 9, 10, 11, 18, 19, 20, 21, 24, 25, 27} : Finset ℕ) := by
      decide
    intro b d h
    have h' : (1 + 3 ^ (b % 29) + 3 ^ (d % 29)) % 59 = 0 := by
      rw [Nat.add_mod, Nat.add_mod 1, hpow59 b, hpow59 d, ← Nat.add_mod 1, ← Nat.add_mod] at h
      exact h
    exact hfin (b % 29) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
      (d % 29) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) h'
  · have h83 : 3 ^ 41 % 83 = 1 := by norm_num
    have hpow83 : ∀ n : ℕ, 3 ^ n % 83 = 3 ^ (n % 41) % 83 := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n 41]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h83, one_pow]
      simp
    have hfin : ∀ x ∈ Finset.range 41, ∀ y ∈ Finset.range 41,
        (1 + 3 ^ x + 3 ^ y) % 83 = 0 →
        x ∈ ({0, 4, 6, 8, 9, 12, 13, 15, 18, 19, 20, 21, 22, 23, 26, 28, 29, 32, 33, 35, 37} : Finset ℕ) := by
      decide
    intro b d h
    have h' : (1 + 3 ^ (b % 41) + 3 ^ (d % 41)) % 83 = 0 := by
      rw [Nat.add_mod, Nat.add_mod 1, hpow83 b, hpow83 d, ← Nat.add_mod 1, ← Nat.add_mod] at h
      exact h
    exact hfin (b % 41) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
      (d % 41) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) h'
