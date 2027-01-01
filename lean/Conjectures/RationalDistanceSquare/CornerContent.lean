import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.CornerContent : (by
  classical
  exact ∀ P Q b c t : ℤ, Int.gcd P Q = 1 → b = Q ^ 2 - 4 * P ^ 2 → c = 4 * Q ^ 2 - P ^ 2 → t = b + c - 4 * P * Q →
    Int.gcd t b ∣ 161 ∧ Int.gcd t c ∣ 161) := by
  intro P Q b c t hPQ hb hc ht
  have bound (x y a s : ℤ) (hcop : Int.gcd x y = 1)
      (ha : a = y ^ 2 - 4 * x ^ 2)
      (hs : s = 5 * y ^ 2 - 5 * x ^ 2 - 4 * x * y) :
      Int.gcd s a ∣ (161 : ℕ) := by
    let d := Int.gcd s a
    let p : ZMod d := (x : ZMod d)
    let q : ZMod d := (y : ZMod d)
    let u : ZMod d := (Int.gcdA x y : ZMod d)
    let v : ZMod d := (Int.gcdB x y : ZMod d)
    have ha0 : (a : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd a d).mpr (Int.gcd_dvd_right s a)
    have hs0 : (s : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd s d).mpr (Int.gcd_dvd_left s a)
    have hq : q ^ 2 = 4 * p ^ 2 := by
      apply sub_eq_zero.mp
      simpa only [ha, p, q, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using ha0
    have hcross : 15 * p ^ 2 = 4 * p * q := by
      have h : 5 * q ^ 2 - 5 * p ^ 2 - 4 * p * q = 0 := by
        simpa only [hs, p, q, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hs0
      calc
        15 * p ^ 2 = 5 * q ^ 2 - 5 * p ^ 2 := by rw [hq]; ring
        _ = 4 * p * q := sub_eq_zero.mp h
    have hpower : (161 : ZMod d) * p ^ 4 = 0 := by
      have hsq : 225 * p ^ 4 = 64 * p ^ 4 := calc
        225 * p ^ 4 = (15 * p ^ 2) ^ 2 := by ring
        _ = (4 * p * q) ^ 2 := congrArg (fun z : ZMod d => z ^ 2) hcross
        _ = 16 * p ^ 2 * q ^ 2 := by ring
        _ = 64 * p ^ 4 := by rw [hq]; ring
      calc
        (161 : ZMod d) * p ^ 4 = 225 * p ^ 4 - 64 * p ^ 4 := by ring
        _ = 0 := sub_eq_zero.mpr hsq
    have hbezInt : (1 : ℤ) = x * Int.gcdA x y + y * Int.gcdB x y := by
      simpa only [hcop, Int.natCast_one] using Int.gcd_eq_gcd_ab x y
    have hbez : (1 : ZMod d) = p * u + q * v := by
      simpa only [p, q, u, v, Int.cast_one, Int.cast_add, Int.cast_mul] using
        congrArg (fun z : ℤ => (z : ZMod d)) hbezInt
    let w : ZMod d := p * u ^ 2 + 2 * q * u * v + 4 * p * v ^ 2
    have hw : (1 : ZMod d) = p * w := calc
      1 = (p * u + q * v) ^ 2 := by rw [← hbez, one_pow]
      _ = p ^ 2 * u ^ 2 + 2 * p * q * u * v + q ^ 2 * v ^ 2 := by ring
      _ = p * w := by
        rw [hq]
        unfold w
        ring
    have h161 : (161 : ZMod d) = 0 := calc
      161 = 161 * (1 : ZMod d) ^ 4 := by simp
      _ = (161 * p ^ 4) * w ^ 4 := by rw [hw, mul_pow, mul_assoc]
      _ = 0 := by rw [hpower, zero_mul]
    exact (ZMod.natCast_eq_zero_iff 161 d).mp (by simpa only [Nat.cast_ofNat] using h161)
  constructor
  · exact bound P Q b t hPQ hb (by rw [ht, hb, hc]; ring)
  · have hcop : Int.gcd Q (-P) = 1 := by
      simpa only [Int.gcd_def, Int.natAbs_neg, Nat.gcd_comm Q.natAbs P.natAbs] using hPQ
    have h := bound Q (-P) (-c) (-t) hcop (by rw [hc]; ring) (by rw [ht, hb, hc]; ring)
    simpa only [Int.gcd_def, Int.natAbs_neg] using h
