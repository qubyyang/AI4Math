import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

private theorem exceptional_cyclotomic_nine (R : Type*) [CommRing R] :
    cyclotomic 9 R = X ^ 6 + X ^ 3 + 1 := by
  change cyclotomic (3 * 3) R = _
  rw [← cyclotomic_expand_eq_cyclotomic Nat.prime_three (dvd_refl 3) R]
  simp only [cyclotomic_three, map_add, map_pow, map_one, expand_X] <;> ring

private theorem exceptional_cyclotomic_twelve (R : Type*) [CommRing R] :
    cyclotomic 12 R = X ^ 4 - X ^ 2 + 1 := by
  change cyclotomic (6 * 2) R = _
  rw [← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 6) R]
  simp only [cyclotomic_six, map_add, map_sub, map_pow, map_one, expand_X] <;> ring

private theorem exceptional_cyclotomic_eighteen (R : Type*) [CommRing R] :
    cyclotomic 18 R = X ^ 6 - X ^ 3 + 1 := by
  change cyclotomic (6 * 3) R = _
  rw [← cyclotomic_expand_eq_cyclotomic Nat.prime_three (by decide : 3 ∣ 6) R]
  simp only [cyclotomic_six, map_add, map_sub, map_pow, map_one, expand_X] <;> ring

private theorem exceptional_cyclotomic_thirty (R : Type*) [CommRing R] :
    cyclotomic 30 R = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  have h : cyclotomic 30 ℤ = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
    apply mul_right_cancel₀ (cyclotomic_ne_zero 6 ℤ)
    change cyclotomic (6 * 5) ℤ * cyclotomic 6 ℤ = _
    rw [← cyclotomic_expand_eq_cyclotomic_mul Nat.prime_five (by decide : ¬ 5 ∣ 6) ℤ]
    simp only [cyclotomic_six, map_add, map_sub, map_pow, map_one, expand_X] <;> ring
  rw [← map_cyclotomic_int, h]
  simp

private theorem exceptional_eval_zmod (q m n : ℕ) :
    (cyclotomic m (ZMod n)).eval (q : ZMod n) =
      Int.castRingHom (ZMod n) ((cyclotomic m ℤ).eval (q : ℤ)) := by
  rw [← map_cyclotomic_int m (ZMod n), eval_natCast_map]

private theorem exceptional_gcd_residue (q m : ℕ) [NeZero m] :
    Nat.gcd ((cyclotomic m ℤ).eval (q : ℤ)).natAbs m =
      Nat.gcd ((cyclotomic m (ZMod m)).eval (q : ZMod m)).val m := by
  rw [exceptional_eval_zmod, Int.coe_castRingHom]
  let a := (cyclotomic m ℤ).eval (q : ℤ)
  have h := Int.gcd_emod a (m : ℤ)
  rw [← ZMod.val_intCast (n := m) a] at h
  simpa only [Int.gcd_def, Int.natAbs_natCast] using h.symm

private theorem exceptional_gcd_cases (q m : ℕ)
    (hm : m = 9 ∨ m = 12 ∨ m = 18 ∨ m = 30) :
    let B := Nat.gcd ((cyclotomic m ℤ).eval (q : ℤ)).natAbs m
    B = 1 ∨ (B = 3 ∧ 9 ∣ m) := by
  dsimp only
  rcases hm with rfl | rfl | rfl | rfl
  · rw [exceptional_gcd_residue, exceptional_cyclotomic_nine]
    simp only [eval_add, eval_X, eval_pow, eval_one]
    generalize (q : ZMod 9) = r
    fin_cases r <;> decide
  · rw [exceptional_gcd_residue, exceptional_cyclotomic_twelve]
    simp only [eval_add, eval_sub, eval_X, eval_pow, eval_one]
    generalize (q : ZMod 12) = r
    fin_cases r <;> decide
  · rw [exceptional_gcd_residue, exceptional_cyclotomic_eighteen]
    simp only [eval_add, eval_sub, eval_X, eval_pow, eval_one]
    generalize (q : ZMod 18) = r
    fin_cases r <;> decide
  · rw [exceptional_gcd_residue, exceptional_cyclotomic_thirty]
    simp only [eval_add, eval_sub, eval_X, eval_pow, eval_one]
    generalize (q : ZMod 30) = r
    fin_cases r <;> decide

theorem Conjectures.Liuxiv.ExceptionalWeylPrimitiveOrders : (∀ (q m : ℕ), 2 ≤ q → m ∈ ({9, 12, 18, 30} : Finset ℕ) →
  let N := ((Polynomial.cyclotomic m ℤ).eval (q : ℤ)).natAbs
  let B := Nat.gcd N m
  B ≤ 3 ∧ 1 < N / B ∧ Nat.Coprime (N / B) m ∧
  ∃ p : ℕ, p.Prime ∧ p ∣ N / B ∧ p ∣ N ∧ ¬p ∣ m ∧ ¬p ∣ q ∧
    orderOf (q : ZMod p) = m ∧ m ∣ p - 1 ∧
    ∀ D : Finset ℕ, (∀ d ∈ D, ¬m ∣ d) → ¬p ∣ ∏ d ∈ D, (q ^ d - 1)) := by
  intro q m hq hm N B
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have hm_gt : 1 < m := by omega
  have hN : 3 < N := by
    change 3 < ((cyclotomic m ℤ).eval (q : ℤ)).natAbs
    rcases eq_or_lt_of_le hq with h | hq'
    · rw [← h]
      rcases hm with rfl | rfl | rfl | rfl <;>
        simp only [exceptional_cyclotomic_nine, exceptional_cyclotomic_twelve,
          exceptional_cyclotomic_eighteen, exceptional_cyclotomic_thirty,
          eval_add, eval_sub, eval_X, eval_pow, eval_one] <;> decide
    · have ht : 2 ≤ m.totient := by
        rcases hm with rfl | rfl | rfl | rfl <;> decide
      have hl : (q - 1) ^ m.totient < N :=
        sub_one_pow_totient_lt_natAbs_cyclotomic_eval hm_gt (by omega)
      have hpow : (2 : ℕ) ^ 2 ≤ (q - 1) ^ m.totient := calc
        (2 : ℕ) ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ _ := Nat.pow_le_pow_right (by omega) ht
      exact (show 3 ≤ (2 : ℕ) ^ 2 by decide).trans_lt (hpow.trans_lt hl)
  have hgcd : B = 1 ∨ (B = 3 ∧ 9 ∣ m) := exceptional_gcd_cases q m hm
  have hB : B ≤ 3 := by
    rcases hgcd with h | ⟨h, _⟩ <;> rw [h] <;> decide
  have hmul : (N / B) * B = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N m)
  have hdiv : N / B ∣ N := ⟨B, hmul.symm⟩
  have hquot : 1 < N / B := by
    apply lt_of_not_ge
    intro hle
    have h := Nat.mul_le_mul_right B hle
    rw [hmul, one_mul] at h
    exact (not_le_of_gt (hB.trans_lt hN)) h
  have hco : Nat.Coprime (N / B) m := by
    rcases hgcd with hB1 | ⟨hB3, hm9⟩
    · rw [hB1, Nat.div_one]
      exact hB1
    · apply Nat.coprime_of_dvd
      intro p hp hpquot hpm
      have hpB : p ∣ B := Nat.dvd_gcd (hpquot.trans hdiv) hpm
      have hp3 : p ∣ 3 := by simpa only [hB3] using hpB
      have he : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
      subst p
      have h9N : 9 ∣ N := by
        rw [← hmul]
        exact Nat.mul_dvd_mul hpquot (by simp [hB3] : 3 ∣ B)
      have h9B : 9 ∣ B := Nat.dvd_gcd h9N hm9
      rw [hB3] at h9B
      exact (by decide : ¬ (9 : ℕ) ∣ 3) h9B
  obtain ⟨p, hp, hpquot⟩ := Nat.exists_prime_and_dvd (ne_of_gt hquot)
  have hpN : p ∣ N := hpquot.trans hdiv
  have hpm : ¬ p ∣ m := fun hd =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpquot, hd⟩) hco
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (m : ZMod p) := ⟨fun h => hpm ((ZMod.natCast_eq_zero_iff m p).mp h)⟩
  have hroot : (cyclotomic m (ZMod p)).IsRoot (q : ZMod p) := by
    rw [IsRoot.def, exceptional_eval_zmod, Int.coe_castRingHom]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hpN)
  have hprim : IsPrimitiveRoot (q : ZMod p) m := isRoot_cyclotomic_iff.mp hroot
  have horder : orderOf (q : ZMod p) = m := hprim.eq_orderOf.symm
  have hq0 : (q : ZMod p) ≠ 0 := hprim.ne_zero (by omega)
  have hpq : ¬ p ∣ q := fun hd => hq0 ((ZMod.natCast_eq_zero_iff q p).mpr hd)
  refine ⟨hB, hquot, hco, p, hp, hpquot, hpN, hpm, hpq, horder, ?_, ?_⟩
  · rw [← horder]
    exact ZMod.orderOf_dvd_card_sub_one hq0
  · intro D hD
    apply hp.coprime_iff_not_dvd.mp
    apply Nat.Coprime.prod_right
    intro d hd
    apply hp.coprime_iff_not_dvd.mpr
    intro hpd
    have hqd : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
    have hz := (ZMod.natCast_eq_zero_iff (q ^ d - 1) p).mpr hpd
    rw [Nat.cast_sub hqd, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
    exact hD d hd ((hprim.pow_eq_one_iff_dvd d).mp hz)
