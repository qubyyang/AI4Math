import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.EdgeSquareClass : (by
  classical
  exact ∀ p : ℚ, 0 < p → IsSquare (p * (3 * p - p ^ 2 - 1)) → IsSquare p) := by
  classical
  intro p hp hs
  let a : ℕ := p.num.natAbs
  let b : ℕ := p.den
  have haint : (a : ℤ) = p.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hp).le
  have haq : (a : ℚ) = (p.num : ℚ) := by exact_mod_cast haint
  have hba : (b : ℚ) * p = (a : ℚ) := by
    rw [haq]
    exact Rat.den_mul_eq_num p
  have hab : a.Coprime b := p.reduced
  rcases hs with ⟨s, hs⟩
  have hterm : 0 ≤ 3 * p - p ^ 2 - 1 := by
    refine nonneg_of_mul_nonneg_right ?_ hp
    rw [hs]
    exact mul_self_nonneg s
  have hpoly : (3 * p - p ^ 2 - 1) * (b : ℚ) ^ 2 =
      3 * (a : ℚ) * (b : ℚ) - ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) := by
    calc
      _ = 3 * ((b : ℚ) * p) * (b : ℚ) -
          (((b : ℚ) * p) ^ 2 + (b : ℚ) ^ 2) := by ring
      _ = _ := by rw [hba]
  have hle : a ^ 2 + b ^ 2 ≤ 3 * a * b := by
    have h := mul_nonneg hterm (sq_nonneg (b : ℚ))
    rw [hpoly] at h
    exact_mod_cast (sub_nonneg.mp h)
  let c : ℕ := 3 * a * b - (a ^ 2 + b ^ 2)
  have hsum : c + (a ^ 2 + b ^ 2) = 3 * a * b := Nat.sub_add_cancel hle
  have hcq : (c : ℚ) = 3 * (a : ℚ) * (b : ℚ) - ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) := by
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast hsum
  have hclear : ((a * b * c : ℕ) : ℚ) = (s * (b : ℚ) ^ 2) * (s * (b : ℚ) ^ 2) := by
    simp only [Nat.cast_mul]
    calc
      (a : ℚ) * (b : ℚ) * (c : ℚ) =
          (p * (3 * p - p ^ 2 - 1)) * (b : ℚ) ^ 4 := by
        rw [hcq, ← hpoly, ← hba]
        ring
      _ = _ := by rw [hs] <;> ring
  have hsqN : IsSquare (a * b * c) :=
    Rat.isSquare_natCast_iff.mp ⟨s * (b : ℚ) ^ 2, hclear⟩
  have coprime_c (x y : ℕ) (hxy : x.Coprime y)
      (he : c + (x ^ 2 + y ^ 2) = 3 * x * y) : x.Coprime c := by
    apply Nat.coprime_of_dvd
    intro q hq hqx hqc
    have hx2 : q ∣ x ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hqx x
    have hprod : q ∣ 3 * x * y :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqx 3) y
    have htotal : q ∣ c + x ^ 2 + y ^ 2 := by
      rwa [add_assoc, he]
    have hy2 : q ∣ y ^ 2 := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub htotal (dvd_add hqc hx2)
    rw [pow_two] at hy2
    have hqy : q ∣ y := (hq.dvd_mul.mp hy2).elim id id
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqx hqy hxy
  have hac : a.Coprime c := coprime_c a b hab hsum
  have hbc : b.Coprime c := coprime_c b a hab.symm (by
    calc
      c + (b ^ 2 + a ^ 2) = c + (a ^ 2 + b ^ 2) := by ring
      _ = 3 * a * b := hsum
      _ = 3 * b * a := by ring)
  have square_factor {u v : ℕ} (huv : u.Coprime v) (hsq : IsSquare (u * v)) :
      IsSquare u := by
    refine Nat.isSquare_iff_even_factorization.mpr ?_
    intro q hq
    by_cases hqu : q ∣ u
    · have hqv : ¬ q ∣ v := fun hqv =>
        Nat.not_coprime_of_dvd_of_dvd hq.one_lt hqu hqv huv
      have h := Nat.isSquare_iff_even_factorization.mp hsq q hq
      simpa only [Nat.factorization_mul_apply_of_coprime huv,
        Nat.factorization_eq_zero_of_not_dvd hqv, add_zero] using h
    · simp [Nat.factorization_eq_zero_of_not_dvd hqu]
  have habsq : IsSquare (a * b) := square_factor (hac.mul_left hbc) hsqN
  have hsa : IsSquare a := square_factor hab habsq
  have hsb : IsSquare b := square_factor hab.symm (by
    simpa only [mul_comm b a] using habsq)
  apply Rat.isSquare_iff.mpr
  refine ⟨?_, hsb⟩
  rw [← haint]
  exact Int.isSquare_natCast_iff.mpr hsa
