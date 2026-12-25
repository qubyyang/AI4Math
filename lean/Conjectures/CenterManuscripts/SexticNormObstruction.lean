import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.CenterManuscripts.SexticNormObstruction : (by
  classical
  exact ∀ N h : ℕ, Nat.Prime N → 5 ≤ N → 0 < h → (Odd h ∨ 7^h < 2^(N-1)) → ∀ j : ℕ, let M := 17*(2^N-1); ¬ Nat.ModEq M (7^h) (2^j) ∧ ¬ Nat.ModEq M (7^h+2^j) 0) := by
  intro N h _ hN hh hcase j M
  by_cases ho : Odd h
  · have hseven : Nat.ModEq 17 ((7 ^ h) ^ 8) 16 := by
      obtain ⟨k, hk⟩ := ho
      rw [← pow_mul, Nat.mul_comm h 8, pow_mul, hk, pow_succ, pow_mul]
      have hu : Nat.ModEq 17 ((7 ^ 8) ^ 2) 1 := by decide
      have hv : Nat.ModEq 17 (7 ^ 8) 16 := by decide
      simpa only [one_pow, one_mul] using (hu.pow k).mul hv
    have avoid : ∀ t : ℕ, ¬ Nat.ModEq 17 (7 ^ h) (2 ^ t) := by
      intro t he
      have htwo : Nat.ModEq 17 ((2 ^ t) ^ 8) 1 := by
        rw [← pow_mul, Nat.mul_comm t 8, pow_mul]
        have hu : Nat.ModEq 17 (2 ^ 8) 1 := by decide
        simpa only [one_pow] using hu.pow t
      exact (by decide : ¬ Nat.ModEq 17 16 1)
        (hseven.symm.trans ((he.pow 8).trans htwo))
    constructor
    · intro he
      exact avoid j (Nat.ModEq.of_mul_right (2 ^ N - 1) he)
    · intro he
      have hs : Nat.ModEq 17 (7 ^ h + 2 ^ j) 0 :=
        Nat.ModEq.of_mul_right (2 ^ N - 1) he
      have hz : Nat.ModEq 17 (2 ^ (4 + j) + 2 ^ j) 0 := by
        rw [pow_add, ← Nat.succ_mul]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 17 (2 ^ j))
      exact avoid (4 + j) (Nat.ModEq.add_right_cancel' (2 ^ j) (hs.trans hz.symm))
  have hsmall := hcase.resolve_left ho
  have hres : (7 ^ h) % 4 = 1 := by
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho
    have hu : Nat.ModEq 4 (7 ^ 2) 1 := by decide
    have hv : Nat.ModEq 4 (7 ^ h) 1 := by
      rw [hk, ← two_mul, pow_mul]
      simpa only [one_pow] using hu.pow k
    exact hv
  have hlarge : 7 ≤ 7 ^ h := Nat.pow_le_pow_right (by decide : 0 < 7) (show 1 ≤ h from hh)
  have hsize : 2 ^ N = 2 ^ (N - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hperiod : Nat.ModEq (2 ^ N - 1) (2 ^ N) 1 :=
    Nat.modEq_sub (Nat.one_le_pow N 2 (by decide))
  have hred : Nat.ModEq (2 ^ N - 1) (2 ^ (j % N)) (2 ^ j) := by
    have he := (hperiod.pow (j / N)).mul_left (2 ^ (j % N))
    rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at he
    exact he.symm
  have hr : j % N ≤ N - 1 := by
    have := Nat.mod_lt j (by omega : 0 < N)
    omega
  have hbound : 2 ^ (j % N) ≤ 2 ^ (N - 1) :=
    Nat.pow_le_pow_right (by decide) hr
  have hfour (t : ℕ) (ht : 2 ≤ t) : (2 ^ t) % 4 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (pow_dvd_pow (2 : ℕ) ht)
  constructor
  · intro he
    have he' := (Nat.ModEq.of_mul_left 17 he).trans hred.symm
    have heq := he'.eq_of_lt_of_lt (by omega) (by omega)
    have ht : 2 ≤ j % N := by
      by_contra! hlt
      have hb : 2 ^ (j % N) ≤ 2 ^ 1 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have := hfour (j % N) ht
    omega
  · intro he
    have hs := (hred.add_left (7 ^ h)).trans (Nat.ModEq.of_mul_left 17 he)
    have hpos : 0 < 7 ^ h + 2 ^ (j % N) :=
      Nat.add_pos_left (Nat.pow_pos (by decide : 0 < 7)) _
    have hle := Nat.le_of_dvd hpos (Nat.modEq_zero_iff_dvd.mp hs)
    have hedge : 7 ^ h + 1 = 2 ^ (N - 1) := by omega
    have hmod := hfour (N - 1) (by omega)
    rw [← hedge] at hmod
    omega
