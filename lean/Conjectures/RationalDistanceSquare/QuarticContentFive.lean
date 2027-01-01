import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.RationalDistanceSquare.QuarticContentFive : (by
  classical
  exact ∀ a b c d : ℕ, (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      Nat.Coprime a b ∧ Nat.Coprime c d ∧ Odd c ∧ Odd d ∧
      b ^ 2 * c ^ 2 = b ^ 2 * d ^ 2 + a ^ 2 * (4 * c ^ 2 + d ^ 2)) →
    a ^ 2 + b ^ 2 = c ^ 2 ∧ d ^ 2 + 4 * a ^ 2 = b ^ 2) := by
  intro a b c d h
  rcases h with ⟨ha, hb, _, _, hab, hcd, hoc, hod, he⟩
  have ha₂ : 0 < a ^ 2 := Nat.pow_pos_iff.mpr (Or.inl ha)
  have hb₂ : 0 < b ^ 2 := Nat.pow_pos_iff.mpr (Or.inl hb)
  have hle : d ^ 2 ≤ c ^ 2 :=
    Nat.le_of_mul_le_mul_left (by omega) hb₂
  have he' : b ^ 2 * (c ^ 2 - d ^ 2) = a ^ 2 * (4 * c ^ 2 + d ^ 2) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hab₂ : Nat.Coprime (a ^ 2) (b ^ 2) := hab.pow 2 2
  obtain ⟨k, hk⟩ : a ^ 2 ∣ c ^ 2 - d ^ 2 :=
    hab₂.dvd_of_dvd_mul_left ⟨4 * c ^ 2 + d ^ 2, he'⟩
  have hform : 4 * c ^ 2 + d ^ 2 = b ^ 2 * k := by
    apply Nat.eq_of_mul_eq_mul_left ha₂
    calc
      a ^ 2 * (4 * c ^ 2 + d ^ 2) = b ^ 2 * (c ^ 2 - d ^ 2) := he'.symm
      _ = a ^ 2 * (b ^ 2 * k) := by rw [hk] <;> ac_rfl
  have hfiveC : k ∣ 5 * c ^ 2 := by
    refine ⟨a ^ 2 + b ^ 2, ?_⟩
    calc
      5 * c ^ 2 = (c ^ 2 - d ^ 2) + (4 * c ^ 2 + d ^ 2) := by omega
      _ = k * (a ^ 2 + b ^ 2) := by
        rw [hk, hform, Nat.mul_add] <;> ac_rfl
  have hfiveD : k ∣ 5 * d ^ 2 := by
    have h₁ : k ∣ 4 * c ^ 2 + d ^ 2 := ⟨b ^ 2, hform.trans (Nat.mul_comm _ _)⟩
    have h₂ : k ∣ c ^ 2 - d ^ 2 := ⟨a ^ 2, hk.trans (Nat.mul_comm _ _)⟩
    have hdiff : (4 * c ^ 2 + d ^ 2) - 4 * (c ^ 2 - d ^ 2) = 5 * d ^ 2 := by
      omega
    rw [← hdiff]
    exact Nat.dvd_sub h₁ (Nat.dvd_mul_left_of_dvd h₂ 4)
  have hcd₂ : Nat.Coprime (c ^ 2) (d ^ 2) := hcd.pow 2 2
  have hfive := Nat.dvd_gcd hfiveC hfiveD
  rw [Nat.gcd_mul_left, hcd₂.gcd_eq_one, Nat.mul_one] at hfive
  rcases (Nat.dvd_prime Nat.prime_five).mp hfive with hk₁ | hk₅
  · exfalso
    have oddSquare (n : ℕ) (hn : Odd n) : n ^ 2 % 8 = 1 := by
      have hodd : (n % 8) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)]
        exact Nat.odd_iff.mp hn
      have hres : ∀ r : Fin 8, r.val % 2 = 1 → r.val ^ 2 % 8 = 1 := by decide
      rw [Nat.pow_mod]
      exact hres ⟨n % 8, Nat.mod_lt n (by decide)⟩ hodd
    have hbEq : 4 * c ^ 2 + d ^ 2 = b ^ 2 := by simpa [hk₁] using hform
    have hbMod : b ^ 2 % 8 = 5 := by
      rw [← hbEq, Nat.add_mod, Nat.mul_mod 4, oddSquare c hoc, oddSquare d hod]
    have hres : ∀ r : Fin 8, r.val ^ 2 % 8 ≠ 5 := by decide
    rw [Nat.pow_mod] at hbMod
    exact hres ⟨b % 8, Nat.mod_lt b (by decide)⟩ hbMod
  · subst k
    constructor <;> omega
