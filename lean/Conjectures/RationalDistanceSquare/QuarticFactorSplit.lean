import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Lift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.QuarticFactorSplit : (by
  classical
  exact ∀ u v e : ℕ, (0 < u ∧ 0 < v ∧ 0 < e ∧ Nat.Coprime u v ∧
      (u ^ 2 + v ^ 2) ^ 2 + u ^ 2 * v ^ 2 = e ^ 2) →
    ∃ a b c d : ℕ, c < e ∧ (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      Nat.Coprime a b ∧ Nat.Coprime c d ∧ Odd c ∧ Odd d ∧
      b ^ 2 * c ^ 2 = b ^ 2 * d ^ 2 + a ^ 2 * (4 * c ^ 2 + d ^ 2))) := by
  classical
  have splitEven (u v e : ℕ) (hu : 0 < u) (hv : 0 < v) (he : 0 < e)
      (huv : Nat.Coprime u v) (hquartic : (u ^ 2 + v ^ 2) ^ 2 + u ^ 2 * v ^ 2 = e ^ 2)
      (hue : Even u) (hvo : Odd v) :
      ∃ a b c d : ℕ, c < e ∧ (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        Nat.Coprime a b ∧ Nat.Coprime c d ∧ Odd c ∧ Odd d ∧
        b ^ 2 * c ^ 2 = b ^ 2 * d ^ 2 + a ^ 2 * (4 * c ^ 2 + d ^ 2)) := by
    have hcopu : Nat.Coprime (u ^ 2 + v ^ 2) u :=
      (Nat.add_coprime_iff_right (a := u ^ 2) (b := v ^ 2) (c := u)
        ⟨u, pow_two u⟩).2 (huv.symm.pow_left 2)
    have hcopv : Nat.Coprime (u ^ 2 + v ^ 2) v :=
      (Nat.add_coprime_iff_left (a := u ^ 2) (b := v ^ 2) (c := v)
        ⟨v, pow_two v⟩).2 (huv.pow_left 2)
    have hcast : Int.gcd (↑(u ^ 2 + v ^ 2 : ℕ)) (↑(u * v : ℕ)) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (hcopu.mul_right hcopv).gcd_eq_one
    have hgc : Int.gcd ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) ((u : ℤ) * (v : ℤ)) = 1 := by
      simpa only [Int.natCast_add, Int.natCast_pow, Int.natCast_mul] using hcast
    have hquarticInt : ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) ^ 2 +
        (u : ℤ) ^ 2 * (v : ℤ) ^ 2 = (e : ℤ) ^ 2 := by
      exact_mod_cast hquartic
    have ht : PythagoreanTriple ((u : ℤ) ^ 2 + (v : ℤ) ^ 2)
        ((u : ℤ) * (v : ℤ)) (e : ℤ) := by
      unfold PythagoreanTriple
      convert hquarticInt using 1 <;> ring
    have hu2 : (u : ℤ) % 2 = 0 :=
      Int.emod_eq_zero_of_dvd (Int.natCast_dvd.mpr hue.two_dvd)
    have hv2 : (v : ℤ) % 2 = 1 := Int.odd_iff.mp ((Int.odd_natCast v).mpr hvo)
    have hoddLeg : ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) % 2 = 1 := by
      rw [Int.add_emod, Int.sq_emod_two, Int.sq_emod_two, hu2, hv2] <;> decide
    have heInt : (0 : ℤ) < e := by exact_mod_cast he
    obtain ⟨m, n, hdiff, hprod, hsum, _, _, hm⟩ := ht.coprime_classification' hgc hoddLeg heInt
    have huvPos : (0 : ℤ) < (u : ℤ) * (v : ℤ) := by
      exact mul_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
    have hnInt : 0 < n := by
      by_contra! hn
      have hnon : 2 * m * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by decide) hm) hn
      rw [← hprod] at hnon
      exact (not_lt_of_ge hnon) huvPos
    have hlegInt : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + n ^ 2 = m ^ 2 :=
      eq_sub_iff_add_eq.mp hdiff
    have hmOdd : Odd m := by
      have hmod : ((u : ℤ) ^ 2 + (v : ℤ) ^ 2 + n ^ 2) % 4 = m ^ 2 % 4 :=
        congrArg (fun x : ℤ => x % 4) hlegInt
      rw [Int.add_emod ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) (n ^ 2) 4,
        Int.add_emod ((u : ℤ) ^ 2) ((v : ℤ) ^ 2) 4] at hmod
      simp only [Int.sq_emod_four, hu2, hv2] at hmod
      apply Int.odd_iff.mpr
      have hn2 := Int.emod_two_eq_zero_or_one n
      omega
    have hnNonneg := hnInt.le
    lift m to ℕ using hm
    lift n to ℕ using hnNonneg
    have hleg : u ^ 2 + v ^ 2 + n ^ 2 = m ^ 2 := by exact_mod_cast hlegInt
    have hmn : u * v = 2 * m * n := by exact_mod_cast hprod
    have hesum : e = m ^ 2 + n ^ 2 := by exact_mod_cast hsum
    have hnpos : 0 < n := by exact_mod_cast hnInt
    have hmo : Odd m := (Int.odd_natCast m).mp hmOdd
    have hmpos : 0 < m := by
      obtain ⟨t, ht⟩ := hmo
      omega
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp hue
    have hkpos : 0 < k := by
      apply Nat.pos_of_mul_pos_left (a := 2)
      rwa [← hk]
    have hkv : k * v = m * n := by
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      simpa only [hk, mul_assoc] using hmn
    let c := Nat.gcd m k
    let a := k / c
    let b := m / c
    have hcm : c ∣ m := Nat.gcd_dvd_left m k
    have hck : c ∣ k := Nat.gcd_dvd_right m k
    have hcpos : 0 < c := Nat.gcd_pos_of_pos_left k hmpos
    have ha : k = c * a := ((mul_comm c a).trans (Nat.div_mul_cancel hck)).symm
    have hb : m = c * b := ((mul_comm c b).trans (Nat.div_mul_cancel hcm)).symm
    have hapos : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ hkpos)
    have hbpos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hmpos)
    have hab : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd (m := m) (n := k) hcpos).symm
    have hsplit : a * v = b * n := by
      apply Nat.mul_left_cancel hcpos
      simpa only [ha, hb, mul_assoc] using hkv
    have hbv : b ∣ v := by
      apply hab.symm.dvd_of_dvd_mul_left
      rw [hsplit]
      exact ⟨n, rfl⟩
    obtain ⟨d, hd⟩ := hbv
    have hdpos : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ hv)
    have hnd : n = a * d := by
      apply Nat.mul_left_cancel hbpos
      rw [← hsplit, hd]
      ring
    have hcu : c ∣ u := ⟨2 * a, by rw [hk, ha]; ring⟩
    have hdv : d ∣ v := ⟨b, hd.trans (mul_comm b d)⟩
    have hco : Odd c := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr hmo).of_dvd_right hcm)
    have hdo : Odd d := Nat.coprime_two_left.mp ((Nat.coprime_two_left.mpr hvo).of_dvd_right hdv)
    have hcle : c ≤ m := Nat.le_of_dvd hmpos hcm
    have hmle : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
    have hnsq : 0 < n ^ 2 := pow_pos hnpos 2
    have hlt : c < e := by omega
    refine ⟨a, b, c, d, hlt, hapos, hbpos, hcpos, hdpos, hab, huv.of_dvd hcu hdv, hco, hdo, ?_⟩
    calc
      b ^ 2 * c ^ 2 = m ^ 2 := by rw [hb]; ring
      _ = u ^ 2 + v ^ 2 + n ^ 2 := hleg.symm
      _ = b ^ 2 * d ^ 2 + a ^ 2 * (4 * c ^ 2 + d ^ 2) := by
        rw [hk, ha, hd, hnd]
        ring
  have oddSquare (n : ℕ) (hn : Odd n) : n ^ 2 % 8 = 1 := by
    have hlt : n % 8 < 8 := Nat.mod_lt _ (by decide)
    have hmod : (n % 8) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8), Nat.odd_iff.mp hn]
    have hr : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rw [Nat.pow_mod n 2 8]
    rcases hr with h | h | h | h <;> norm_num [h]
  intro u v e ⟨hu, hv, he, huv, hquartic⟩
  rcases Nat.even_or_odd u with hue | huo
  · exact splitEven u v e hu hv he huv hquartic hue
      (Nat.coprime_two_left.mp (huv.of_dvd_left hue.two_dvd))
  rcases Nat.even_or_odd v with hve | hvo
  · apply splitEven v u e hv hu he huv.symm _ hve huo
    rw [add_comm (v ^ 2) (u ^ 2), mul_comm (v ^ 2) (u ^ 2)]
    exact hquartic
  exfalso
  have hmod : e ^ 2 % 8 = 5 := calc
    _ = ((u ^ 2 + v ^ 2) ^ 2 + u ^ 2 * v ^ 2) % 8 :=
      congrArg (fun x : ℕ => x % 8) hquartic.symm
    _ = 5 := by
      rw [Nat.add_mod ((u ^ 2 + v ^ 2) ^ 2) (u ^ 2 * v ^ 2) 8,
        Nat.pow_mod (u ^ 2 + v ^ 2) 2 8, Nat.add_mod (u ^ 2) (v ^ 2) 8,
        Nat.mul_mod (u ^ 2) (v ^ 2) 8, oddSquare u huo, oddSquare v hvo] <;> decide
  have hel : e % 8 < 8 := Nat.mod_lt _ (by decide)
  have hr : e % 8 = 0 ∨ e % 8 = 1 ∨ e % 8 = 2 ∨ e % 8 = 3 ∨
      e % 8 = 4 ∨ e % 8 = 5 ∨ e % 8 = 6 ∨ e % 8 = 7 := by omega
  rw [Nat.pow_mod e 2 8] at hmod
  rcases hr with h | h | h | h | h | h | h | h <;> norm_num [h] at hmod
