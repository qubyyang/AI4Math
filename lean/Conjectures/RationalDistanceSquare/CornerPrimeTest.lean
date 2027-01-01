import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.CornerPrimeTest : (by
  classical
  exact ∀ (p : ℕ) (P Q b c t : ℤ), Nat.Prime p → Int.gcd P Q = 1 →
    (p : ℤ) ∣ P * Q → b = Q ^ 2 - 4 * P ^ 2 → c = 4 * Q ^ 2 - P ^ 2 → t = b + c - 4 * P * Q →
    IsSquare (t ^ 2 + b ^ 2) → IsSquare (t ^ 2 + c ^ 2) →
    IsSquare (26 : ZMod p) ∧ IsSquare (41 : ZMod p)) := by
  intro p P Q b c t hp hg hpPQ hb hc ht hbSquare hcSquare
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hProduct : (P : ZMod p) * (Q : ZMod p) = 0 := by
    simpa only [Int.cast_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd (P * Q) p).mpr hpPQ
  have notBothZero (hP : (P : ZMod p) = 0) (hQ : (Q : ZMod p) = 0) : False := by
    obtain ⟨a, d, hBezout⟩ := Int.gcd_dvd_iff.mp (show Int.gcd P Q ∣ (1 : ℕ) by simp [hg])
    have hInt : (1 : ℤ) = P * a + Q * d := hBezout
    have hMod : (1 : ZMod p) = (P : ZMod p) * (a : ZMod p) + (Q : ZMod p) * (d : ZMod p) := by
      simpa only [Int.cast_one, Int.cast_add, Int.cast_mul] using
        congrArg (fun n : ℤ => (n : ZMod p)) hInt
    exact one_ne_zero (by simpa only [hP, hQ, zero_mul, add_zero] using hMod)
  have castSquare (n : ℤ) (h : IsSquare n) : IsSquare (n : ZMod p) := by
    obtain ⟨r, hr⟩ := h
    exact ⟨(r : ZMod p), by rw [hr, Int.cast_mul]⟩
  have removeFourthPower (x k : ZMod p) (hx : x ≠ 0) {y : ZMod p}
      (h : IsSquare y) (he : y = k * x ^ 4) : IsSquare k := by
    obtain ⟨r, hr⟩ := h
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    refine ⟨r / x ^ 2, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 4 hx)
    calc
      k * x ^ 4 = r * r := he.symm.trans hr
      _ = (r / x ^ 2 * x ^ 2) * (r / x ^ 2 * x ^ 2) := by rw [div_mul_cancel₀ r hx2]
      _ = (r / x ^ 2) * (r / x ^ 2) * x ^ 4 := by ring
  subst t
  subst b
  subst c
  have hB := castSquare _ hbSquare
  have hC := castSquare _ hcSquare
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hB hC
  rcases mul_eq_zero.mp hProduct with hP | hQ
  · have hQne : (Q : ZMod p) ≠ 0 := fun hz => notBothZero hP hz
    rw [hP] at hB hC
    exact ⟨removeFourthPower (Q : ZMod p) 26 hQne hB (by ring),
      removeFourthPower (Q : ZMod p) 41 hQne hC (by ring)⟩
  · have hPne : (P : ZMod p) ≠ 0 := fun hz => notBothZero hz hQ
    rw [hQ] at hB hC
    exact ⟨removeFourthPower (P : ZMod p) 26 hPne hC (by ring),
      removeFourthPower (P : ZMod p) 41 hPne hB (by ring)⟩
