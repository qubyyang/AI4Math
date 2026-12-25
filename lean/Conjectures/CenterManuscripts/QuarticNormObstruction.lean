import Mathlib

theorem Conjectures.CenterManuscripts.QuarticNormObstruction : (by
  classical
  exact ∀ b h : ℕ, 0 < b → 0 < h → (Odd h ∨ 2^(4*h)+5^h < 73^b) → ∀ a : ℕ, a ≤ 4*h → ¬ Nat.ModEq (73^b) (5^h) (2^a) ∧ ¬ Nat.ModEq (73^b) (5^h+2^a) 0) := by
  intro b h hb hh hcase a ha
  rcases hcase with hodd | hbound
  · have hd : 73 ∣ (73 : ℕ) ^ b := dvd_pow_self _ hb.ne'
    have h5 : Nat.ModEq 73 ((5 ^ h) ^ 36) 72 := by
      obtain ⟨k, hk⟩ := hodd
      rw [← pow_mul, hk, show (2 * k + 1) * 36 = 72 * k + 36 by omega,
        pow_add, pow_mul]
      have hp : Nat.ModEq 73 (5 ^ 72) 1 := by decide
      have hq : Nat.ModEq 73 (5 ^ 36) 72 := by decide
      simpa only [one_pow, one_mul] using (hp.pow k).mul hq
    have h2 : Nat.ModEq 73 ((2 ^ a) ^ 36) 1 := by
      rw [← pow_mul, Nat.mul_comm a 36, pow_mul]
      have hp : Nat.ModEq 73 (2 ^ 36) 1 := by decide
      simpa only [one_pow] using hp.pow a
    have hne : ¬ Nat.ModEq 73 ((5 ^ h) ^ 36) ((2 ^ a) ^ 36) := by
      intro he
      exact (by decide : ¬ Nat.ModEq 73 72 1) (h5.symm.trans (he.trans h2))
    constructor
    · intro he
      exact hne ((he.of_dvd hd).pow 36)
    · intro he
      have hs := he.of_dvd hd
      have hl := hs.mul_left (5 ^ h)
      have hr := hs.mul_right (2 ^ a)
      rw [mul_add, mul_zero] at hl
      rw [add_mul, zero_mul, add_comm] at hr
      have hsq : Nat.ModEq 73 ((5 ^ h) ^ 2) ((2 ^ a) ^ 2) := by
        rw [sq, sq]
        exact Nat.ModEq.add_right_cancel' _ (hl.trans hr.symm)
      apply hne
      rw [show (36 : ℕ) = 2 * 18 by decide, pow_mul (5 ^ h), pow_mul (2 ^ a)]
      exact hsq.pow 18
  · have hle : (2 : ℕ) ^ a ≤ 2 ^ (4 * h) := Nat.pow_le_pow_right (by decide) ha
    have hsum : (5 : ℕ) ^ h + 2 ^ a < 73 ^ b := by
      rw [Nat.add_comm]
      exact lt_of_le_of_lt (Nat.add_le_add hle (le_refl (5 ^ h))) hbound
    have h5 : (5 : ℕ) ^ h < 73 ^ b := lt_of_le_of_lt (Nat.le_add_right _ _) hsum
    have h2 : (2 : ℕ) ^ a < 73 ^ b := lt_of_le_of_lt (Nat.le_add_left _ _) hsum
    constructor
    · intro he
      have heq := he.eq_of_lt_of_lt h5 h2
      have hd : 5 ∣ (2 : ℕ) ^ a := by
        rw [← heq]
        exact dvd_pow_self 5 hh.ne'
      exact (by decide : ¬ (5 : ℕ) ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hd)
    · intro he
      have heq := he.eq_of_lt_of_lt hsum (by positivity)
      exact (by positivity : 0 < (5 : ℕ) ^ h + 2 ^ a).ne' heq
