import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.EdgeIntegralQuartic : (by
  classical
  exact ∀ s t : ℚ, 0 < s → 0 < t → (s + t) * (s * t - 1) = 2 * (s * t) →
    IsSquare (s * t) → ∃ u v e : ℕ, 0 < u ∧ 0 < v ∧ 0 < e ∧ Nat.Coprime u v ∧
      (u ^ 2 + v ^ 2) ^ 2 + u ^ 2 * v ^ 2 = e ^ 2) := by
  intro s t hs ht hedge hsquare
  obtain ⟨root, hroot⟩ := hsquare
  have hstpos : 0 < s * t := mul_pos hs ht
  have hrootne : root ≠ 0 := by
    intro hzero
    exact hstpos.ne' (by simpa only [hzero, mul_zero] using hroot)
  let k : ℚ := |root|
  have hk : 0 < k := abs_pos.mpr hrootne
  have hst : s * t = k * k := by
    change s * t = |root| * |root|
    rw [← abs_mul, ← hroot, abs_of_pos hstpos]

  let q : ℚ := s / k
  let u : ℕ := q.num.natAbs
  let v : ℕ := q.den
  have hnum : 0 < q.num := Rat.num_pos.mpr (div_pos hs hk)
  have hucast : (u : ℤ) = q.num := Int.natAbs_of_nonneg hnum.le
  have huInt : 0 < (u : ℤ) := hucast.symm ▸ hnum
  have hu : 0 < u := by exact_mod_cast huInt
  have hv : 0 < v := q.den_pos
  have hvRat : 0 < (v : ℚ) := by exact_mod_cast hv
  have hq : s / k = (u : ℚ) / (v : ℚ) := by
    change q = (u : ℚ) / (v : ℚ)
    simpa only [← hucast, Int.cast_natCast] using (Rat.num_div_den q).symm
  have hsV : s * (v : ℚ) = k * (u : ℚ) := by
    simpa only [mul_comm (u : ℚ) k] using (div_eq_div_iff hk.ne' hvRat.ne').mp hq
  have htU : t * (u : ℚ) = k * (v : ℚ) := by
    apply mul_left_cancel₀ hk.ne'
    calc
      k * (t * (u : ℚ)) = t * (k * (u : ℚ)) := by ring
      _ = t * (s * (v : ℚ)) := by rw [← hsV]
      _ = (s * t) * (v : ℚ) := by ring
      _ = k * (k * (v : ℚ)) := by rw [hst, mul_assoc]

  let A : ℚ := (u : ℚ) ^ 2 + (v : ℚ) ^ 2
  let B : ℚ := (u : ℚ) * (v : ℚ)
  have hsum : (s + t) * B = k * A := by
    calc
      (s + t) * B = (s * (v : ℚ)) * u + (t * (u : ℚ)) * v := by
        dsimp [B]
        ring
      _ = k * A := by
        rw [hsV, htU]
        dsimp [A]
        ring
  have hscaled : (k * k - 1) * A = (2 * k) * B := by
    apply mul_left_cancel₀ hk.ne'
    calc
      k * ((k * k - 1) * A) = (k * A) * (k * k - 1) := by ring
      _ = ((s + t) * B) * (k * k - 1) := by rw [← hsum]
      _ = ((s + t) * (k * k - 1)) * B := by ring
      _ = (2 * (k * k)) * B := by rw [← hst, hedge]
      _ = k * ((2 * k) * B) := by ring

  have hscaledSq := congrArg (fun z : ℚ => z ^ 2) hscaled
  have hcore : (A ^ 2 + B ^ 2) * (2 * k) ^ 2 = ((k * k + 1) * A) ^ 2 := by
    linear_combination - hscaledSq
  let r : ℚ := ((k * k + 1) * A) / (2 * k)
  have hden : (2 * k : ℚ) ≠ 0 := (show 0 < (2 * k : ℚ) by positivity).ne'
  have hr : A ^ 2 + B ^ 2 = r * r := by
    dsimp [r]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hden hden)]
    simpa only [pow_two] using hcore
  have hcast : IsSquare (((u ^ 2 + v ^ 2) ^ 2 + u ^ 2 * v ^ 2 : ℕ) : ℚ) := by
    refine ⟨r, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    calc
      ((u : ℚ) ^ 2 + (v : ℚ) ^ 2) ^ 2 + (u : ℚ) ^ 2 * (v : ℚ) ^ 2 =
          A ^ 2 + B ^ 2 := by dsimp [A, B]; ring
      _ = r * r := hr
  obtain ⟨e, he⟩ := Rat.isSquare_natCast_iff.mp hcast
  have hheight : 0 < (u ^ 2 + v ^ 2) ^ 2 + u ^ 2 * v ^ 2 := by positivity
  have hePos : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro he0
    exact hheight.ne' (by simpa only [he0, Nat.zero_mul] using he)
  exact ⟨u, v, e, hu, hv, hePos, q.reduced, by simpa only [pow_two] using he⟩
