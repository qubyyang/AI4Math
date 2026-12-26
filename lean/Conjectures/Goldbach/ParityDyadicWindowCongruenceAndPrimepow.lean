import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.Goldbach.ParityDyadicWindowCongruenceAndPrimepow : (by
  classical
  exact ∀ (N : ℕ), 1 ≤ N →
    (∀ a b : ℕ, N ≤ 3 * a ∧ 3 * a ≤ 2 * N → N ≤ 3 * b ∧ 3 * b ≤ 2 * N →
      (((a : ZMod N) = (b : ZMod N) ↔ a = b) ∧
       ((a : ZMod N) = -(b : ZMod N) ↔ a + b = N))) ∧
    (∀ p j k : ℕ, Nat.Prime p → 1 ≤ j → j < k →
      ¬ (N < 3 * p ^ j ∧ 3 * p ^ k < 2 * N)) ∧
    (∀ p : ℕ, Nat.Prime p →
      ((∃ j k : ℕ, 1 ≤ j ∧ j < k ∧ N ≤ 3 * p ^ j ∧ 3 * p ^ k ≤ 2 * N) ↔
       (p = 2 ∧ ∃ m : ℕ, 1 ≤ m ∧ N = 3 * 2 ^ m)))) := by
  intro N hN
  have growth {p j k d : ℕ} (hp : Nat.Prime p) (hjk : j < k) (hd : d ≤ p) :
      p ^ j * d ≤ p ^ k := by
    calc
      p ^ j * d ≤ p ^ j * p := Nat.mul_le_mul_left _ hd
      _ = p ^ (j + 1) := (pow_succ p j).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hjk
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    have ha' : a < N := by omega
    have hb' : b < N := by omega
    constructor
    · rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    · rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      constructor
      · intro h
        exact Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      · intro h
        rw [h]
  · rintro p j k hp _ hjk ⟨hlo, hhi⟩
    have h₂ := growth hp hjk hp.two_le
    omega
  · intro p hp
    constructor
    · rintro ⟨j, k, hj, hjk, hlo, hhi⟩
      have h₂ := growth hp hjk hp.two_le
      have heq : p = 2 := by
        by_contra hne
        have hp₂ := hp.two_le
        have h₃ := growth hp hjk (show 3 ≤ p by omega)
        omega
      subst p
      exact ⟨rfl, j, hj, by omega⟩
    · rintro ⟨rfl, m, hm, hN'⟩
      refine ⟨m, m + 1, hm, Nat.lt_succ_self m, hN'.le, ?_⟩
      rw [pow_succ]
      omega
