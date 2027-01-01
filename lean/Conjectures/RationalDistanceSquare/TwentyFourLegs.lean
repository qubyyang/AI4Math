import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases

theorem Conjectures.RationalDistanceSquare.TwentyFourLegs : (by
  classical
  exact ∀ p q i j g x : ℕ, Nat.Prime p → Nat.Prime q → 7 ≤ p → 7 ≤ q →
    IsSquare (2 : ZMod p) → IsSquare (2 : ZMod q) →
    2 * x + g * (p ^ i) ^ 2 = g * (q ^ j) ^ 2 → 24 ∣ x) := by
  intro p q i j g x hp hq hpge hqge hpSquare hqSquare heq
  have squarePow (r : ℕ) (hr : Nat.Prime r) (hrge : 7 ≤ r)
      (hrSquare : IsSquare (2 : ZMod r)) (k : ℕ) : (r ^ k) ^ 2 ≡ 1 [MOD 48] := by
    letI : Fact (Nat.Prime r) := ⟨hr⟩
    have hrTwo : r ≠ 2 := by omega
    have h8 := (ZMod.exists_sq_eq_two_iff hrTwo).mp hrSquare
    have hs16 : r ^ 2 ≡ 1 [MOD 16] := by
      refine ((Nat.mod_modEq r 16).symm.pow 2).trans ?_
      have hsmall : r % 16 % 8 = 1 ∨ r % 16 % 8 = 7 := by
        simpa only [Nat.mod_mod_of_dvd r (by decide : 8 ∣ 16)] using h8
      have hlt : r % 16 < 16 := Nat.mod_lt r (by decide)
      generalize r % 16 = t at hsmall hlt ⊢
      interval_cases t <;> first | decide | omega
    have h3 : r % 3 ≠ 0 := by
      intro hz
      have hrEq : r = 3 :=
        (hr.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr hz)
      omega
    have hs3 : r ^ 2 ≡ 1 [MOD 3] := by
      refine ((Nat.mod_modEq r 3).symm.pow 2).trans ?_
      have hlt : r % 3 < 3 := Nat.mod_lt r (by decide)
      have hres : r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hres with h | h <;> rw [h] <;> decide
    have hs48 : r ^ 2 ≡ 1 [MOD 48] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 3)).mp ⟨hs16, hs3⟩
    have hpow : (r ^ k) ^ 2 = (r ^ 2) ^ k := by
      simp only [← pow_mul, Nat.mul_comm k 2]
    rw [hpow]
    simpa only [one_pow] using hs48.pow k
  have hsame : g * (q ^ j) ^ 2 ≡ g * (p ^ i) ^ 2 [MOD 48] :=
    ((squarePow q hq hqge hqSquare j).trans (squarePow p hp hpge hpSquare i).symm).mul_left g
  rw [← heq] at hsame
  have htwo : 2 * x ≡ 0 [MOD 48] :=
    Nat.ModEq.add_right_cancel' (g * (p ^ i) ^ 2) (by simpa only [zero_add] using hsame)
  apply Nat.modEq_zero_iff_dvd.mp
  exact Nat.ModEq.mul_left_cancel' (by decide : (2 : ℕ) ≠ 0)
    (by simpa only [Nat.mul_zero] using htwo)
