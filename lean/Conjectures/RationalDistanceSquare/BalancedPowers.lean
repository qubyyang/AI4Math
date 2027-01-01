import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.BalancedPowers : (by
  classical
  exact ∀ p q i j k l : ℕ, 2 ≤ p → p < q →
    2 * p ^ i < 5 * q ^ j → 2 * q ^ j < 5 * p ^ i → p ^ i ≠ q ^ j →
    2 * p ^ k < 5 * q ^ l → 2 * q ^ l < 5 * p ^ k → p ^ k ≠ q ^ l →
    (p < 7 → i = k) → (q < 7 → j = l) → (i ≠ k ∨ j ≠ l) →
    7 ≤ p ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧
      ((i < k ∧ j < l) ∨ (k < i ∧ l < j))) := by
  intro p q i j k l hp hpq hijP hijQ hijNe hklP hklQ hklNe hpSmall hqSmall hdiff
  have hpOne : 1 ≤ p := by omega
  have hqOne : 1 ≤ q := by omega
  have hqPos : 0 < q := by omega
  have jump (x m n : ℕ) (hx : 7 ≤ x) (hmn : m < n) : 7 * x ^ m ≤ x ^ n := by
    calc
      7 * x ^ m ≤ x * x ^ m := Nat.mul_le_mul_right _ hx
      _ = x ^ (m + 1) := by rw [pow_succ']
      _ ≤ x ^ n := pow_le_pow_right₀ (by omega) (by omega)
  have noOpposite (a b c d : ℕ) (hac : a ≤ c) (hdb : d ≤ b)
      (hgap : a < c ∨ d < b) (hpFix : p < 7 → a = c) (hqFix : q < 7 → b = d)
      (hFirst : 2 * q ^ b < 5 * p ^ a) (hSecond : 2 * p ^ c < 5 * q ^ d) : False := by
    have hlarge : 7 * (p ^ a * q ^ d) ≤ p ^ c * q ^ b := by
      rcases hgap with hlt | hlt
      · have hpSeven : 7 ≤ p := le_of_not_gt (fun h => ne_of_lt hlt (hpFix h))
        calc
          7 * (p ^ a * q ^ d) = (7 * p ^ a) * q ^ d := by rw [Nat.mul_assoc]
          _ ≤ p ^ c * q ^ b :=
            Nat.mul_le_mul (jump p a c hpSeven hlt) (pow_le_pow_right₀ hqOne hdb)
      · have hqSeven : 7 ≤ q := le_of_not_gt (fun h => ne_of_gt hlt (hqFix h))
        calc
          7 * (p ^ a * q ^ d) = p ^ a * (7 * q ^ d) := by ring
          _ ≤ p ^ c * q ^ b :=
            Nat.mul_le_mul (pow_le_pow_right₀ hpOne hac) (jump q d b hqSeven hlt)
    have hrightPos : 0 < 2 * q ^ b := Nat.mul_pos (by decide) (pow_pos hqPos b)
    have hleftPos : 0 < 5 * q ^ d := Nat.mul_pos (by decide) (pow_pos hqPos d)
    have hcross : 4 * (p ^ c * q ^ b) < 25 * (p ^ a * q ^ d) := by
      calc
        4 * (p ^ c * q ^ b) = (2 * p ^ c) * (2 * q ^ b) := by ring
        _ < (5 * q ^ d) * (2 * q ^ b) := Nat.mul_lt_mul_of_pos_right hSecond hrightPos
        _ < (5 * q ^ d) * (5 * p ^ a) := Nat.mul_lt_mul_of_pos_left hFirst hleftPos
        _ = 25 * (p ^ a * q ^ d) := by ring
    omega
  have haligned : (i < k ∧ j < l) ∨ (k < i ∧ l < j) := by
    apply Classical.byContradiction
    intro h
    have hcases : (i ≤ k ∧ l ≤ j ∧ (i < k ∨ l < j)) ∨
        (k ≤ i ∧ j ≤ l ∧ (k < i ∨ j < l)) := by omega
    rcases hcases with ⟨hac, hdb, hgap⟩ | ⟨hac, hdb, hgap⟩
    · exact noOpposite i j k l hac hdb hgap hpSmall hqSmall hijQ hklP
    · exact noOpposite k l i j hac hdb hgap (fun h => (hpSmall h).symm)
        (fun h => (hqSmall h).symm) hklQ hijP
  have hpSeven : 7 ≤ p := by
    apply le_of_not_gt
    intro h
    have heq := hpSmall h
    rcases haligned with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
  have hqSeven : 7 ≤ q := by omega
  have positiveExponent (x y a b : ℕ) (hy : 7 ≤ y)
      (hbound : 2 * y ^ b < 5 * x ^ a) (hne : x ^ a ≠ y ^ b) : 0 < a := by
    apply Classical.byContradiction
    intro ha
    have haz : a = 0 := by omega
    subst a
    rw [pow_zero] at hbound hne
    have hb : b ≠ 0 := by
      intro hb
      exact hne (by simp [hb])
    have hyb : y ≤ y ^ b := le_self_pow₀ (by omega) hb
    omega
  exact ⟨hpSeven,
    positiveExponent p q i j hqSeven hijQ hijNe,
    positiveExponent q p j i hpSeven hijP hijNe.symm,
    positiveExponent p q k l hqSeven hklQ hklNe,
    positiveExponent q p l k hpSeven hklP hklNe.symm,
    haligned⟩
