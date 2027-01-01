import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.QuarticReturn : (by
  classical
  exact ∀ a b c d : ℕ, (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime a b ∧ Odd d ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧ d ^ 2 + 4 * a ^ 2 = b ^ 2) →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 0 < c ∧ Nat.Coprime u v ∧
      (u ^ 2 + v ^ 2) ^ 2 + u ^ 2 * v ^ 2 = c ^ 2) := by
  rintro a b c d ⟨ha, hb, hc, _, hab, hdOdd, hOuter, hInner⟩
  have hda : Nat.Coprime d a := by
    by_contra h
    obtain ⟨p, hp, hpd, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpb : p ∣ b := hp.dvd_of_dvd_pow (n := 2) (by
      rw [← hInner, pow_two d, pow_two a]
      exact dvd_add (hpd.mul_right d) ((hpa.mul_right a).mul_left 4))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hpb⟩) hab
  have hcop : Int.gcd (d : ℤ) ((2 * a : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hdOdd.coprime_two_right.mul_right hda
  have hNat : d * d + (2 * a) * (2 * a) = b * b := calc
    _ = d ^ 2 + 4 * a ^ 2 := by ring
    _ = b ^ 2 := hInner
    _ = b * b := pow_two b
  have hTriple : PythagoreanTriple (d : ℤ) ((2 * a : ℕ) : ℤ) (b : ℤ) := by
    simpa only [PythagoreanTriple, Nat.cast_add, Nat.cast_mul] using
      congrArg (fun k : ℕ => (k : ℤ)) hNat
  have hParity : (d : ℤ) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hdOdd
    apply Int.odd_iff.mp
    refine ⟨(k : ℤ), ?_⟩
    exact_mod_cast hk
  have hbInt : 0 < (b : ℤ) := by exact_mod_cast hb
  obtain ⟨m, n, _, hLeg, hHyp, hmn, _, _⟩ :=
    hTriple.coprime_classification' hcop hParity hbInt
  have hProdInt : (a : ℤ) = m * n := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using hLeg
  have hProd : a = m.natAbs * n.natAbs := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hProdInt
  have hSum : b = m.natAbs ^ 2 + n.natAbs ^ 2 := by
    rw [← @Nat.cast_inj ℤ]
    simpa only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hHyp
  have hPos : 0 < m.natAbs * n.natAbs := hProd ▸ ha
  have hm : 0 < m.natAbs := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hPos)
  have hn : 0 < n.natAbs := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hPos)
  refine ⟨m.natAbs, n.natAbs, hm, hn, hc, ?_, ?_⟩
  · exact hmn
  · calc
      _ = b ^ 2 + a ^ 2 := by rw [hSum, hProd] <;> ring
      _ = c ^ 2 := (add_comm _ _).trans hOuter
