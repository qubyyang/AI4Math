import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.PrimitiveModel : (by
  classical
  exact (∃ a b c d : ℚ,
      a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2 ∧
      (1 + a ^ 2 - b ^ 2) ^ 2 + (1 + a ^ 2 - d ^ 2) ^ 2 = 4 * a ^ 2) ↔
    ∃ X Y N : ℤ, 0 < N ∧ Nat.gcd (Int.gcd X Y) N.natAbs = 1 ∧
      IsSquare (X ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + (Y - N) ^ 2) ∧
      IsSquare (X ^ 2 + (Y - N) ^ 2)) := by
  classical
  constructor
  · rintro ⟨a, b, c, d, hbalance, hgeometry⟩
    let x : ℚ := (1 + a ^ 2 - b ^ 2) / 2
    let y : ℚ := (1 + a ^ 2 - d ^ 2) / 2
    have hx : 2 * x = 1 + a ^ 2 - b ^ 2 := by
      dsimp [x]
      ring
    have hy : 2 * y = 1 + a ^ 2 - d ^ 2 := by
      dsimp [y]
      ring
    have ha : x ^ 2 + y ^ 2 = a ^ 2 := by
      calc
        x ^ 2 + y ^ 2 =
            ((1 + a ^ 2 - b ^ 2) ^ 2 + (1 + a ^ 2 - d ^ 2) ^ 2) / 4 := by
          dsimp [x, y]
          ring
        _ = a ^ 2 := by
          rw [hgeometry]
          ring
    have hb : (x - 1) ^ 2 + y ^ 2 = b ^ 2 := by
      nlinarith only [ha, hx]
    have hc : (x - 1) ^ 2 + (y - 1) ^ 2 = c ^ 2 := by
      nlinarith only [ha, hx, hy, hbalance]
    have hd : x ^ 2 + (y - 1) ^ 2 = d ^ 2 := by
      nlinarith only [ha, hy]
    let P (n : ℕ) : Prop :=
      0 < n ∧ ∃ X Y : ℤ, (X : ℚ) = x * (n : ℚ) ∧ (Y : ℚ) = y * (n : ℚ)
    have hex : ∃ n, P n := by
      refine ⟨x.den * y.den, mul_pos x.den_pos y.den_pos,
        x.num * (y.den : ℤ), y.num * (x.den : ℤ), ?_, ?_⟩
      · simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← mul_assoc,
          Rat.mul_den_eq_num]
      · simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        rw [mul_comm (x.den : ℚ) (y.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
    let n := Nat.find hex
    have hPn : P n := Nat.find_spec hex
    obtain ⟨hn, X, Y, hX, hY⟩ := hPn
    have hprimitive : Nat.gcd (Int.gcd X Y) n = 1 := by
      let g := Nat.gcd (Int.gcd X Y) n
      change g = 1
      by_contra hne
      have hg : (g : ℤ) ∣ (Int.gcd X Y : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (Int.gcd X Y) n)
      have hgX : (g : ℤ) ∣ X := dvd_trans hg (Int.gcd_dvd_left X Y)
      have hgY : (g : ℤ) ∣ Y := dvd_trans hg (Int.gcd_dvd_right X Y)
      have hgn : g ∣ n := Nat.gcd_dvd_right (Int.gcd X Y) n
      obtain ⟨U, hU⟩ := hgX
      obtain ⟨V, hV⟩ := hgY
      obtain ⟨m, hm⟩ := hgn
      have hgm : 0 < g * m := by
        rw [← hm]
        exact hn
      have hgpos : 0 < g := Nat.pos_of_ne_zero (by
        intro hz
        simp [hz] at hgm)
      have hmpos : 0 < m := Nat.pos_of_ne_zero (by
        intro hz
        simp [hz] at hgm)
      have hlarge : 1 < g := lt_of_le_of_ne (Nat.succ_le_of_lt hgpos) (Ne.symm hne)
      have hlt : m < n := calc
        m = 1 * m := (one_mul m).symm
        _ < g * m := Nat.mul_lt_mul_of_pos_right hlarge hmpos
        _ = n := hm.symm
      have hmq : (n : ℚ) = (g : ℚ) * (m : ℚ) := by
        simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℚ)) hm
      have cancel (Z W : ℤ) (z : ℚ) (hZ : (Z : ℚ) = z * (n : ℚ))
          (hW : Z = (g : ℤ) * W) : (W : ℚ) = z * (m : ℚ) := by
        have hWq : (Z : ℚ) = (g : ℚ) * (W : ℚ) := by
          simpa only [Int.cast_mul, Int.cast_natCast] using
            congrArg (fun k : ℤ => (k : ℚ)) hW
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hgpos.ne' : (g : ℚ) ≠ 0)
        calc
          (g : ℚ) * (W : ℚ) = (Z : ℚ) := hWq.symm
          _ = z * (n : ℚ) := hZ
          _ = (g : ℚ) * (z * (m : ℚ)) := by
            rw [hmq]
            ring
      exact (Nat.find_min hex hlt) ⟨hmpos, U, V, cancel X U x hX hU, cancel Y V y hY hV⟩
    have hXm : ((X - (n : ℤ) : ℤ) : ℚ) = (x - 1) * (n : ℚ) := by
      rw [Int.cast_sub, Int.cast_natCast, hX]
      ring
    have hYm : ((Y - (n : ℤ) : ℤ) : ℚ) = (y - 1) * (n : ℚ) := by
      rw [Int.cast_sub, Int.cast_natCast, hY]
      ring
    have scaledSquare (U V : ℤ) (u v r : ℚ)
        (hU : (U : ℚ) = u * (n : ℚ)) (hV : (V : ℚ) = v * (n : ℚ))
        (hr : u ^ 2 + v ^ 2 = r ^ 2) : IsSquare (U ^ 2 + V ^ 2) := by
      apply Rat.isSquare_intCast_iff.mp
      refine (isSquare_iff_exists_sq _).2 ⟨r * (n : ℚ), ?_⟩
      rw [Int.cast_add, Int.cast_pow, Int.cast_pow, hU, hV]
      calc
        (u * (n : ℚ)) ^ 2 + (v * (n : ℚ)) ^ 2 =
            (u ^ 2 + v ^ 2) * (n : ℚ) ^ 2 := by ring
        _ = (r * (n : ℚ)) ^ 2 := by
          rw [hr]
          ring
    refine ⟨X, Y, (n : ℤ), ?_, ?_,
      scaledSquare X Y x y a hX hY ha,
      scaledSquare (X - n) Y (x - 1) y b hXm hY hb,
      scaledSquare (X - n) (Y - n) (x - 1) (y - 1) c hXm hYm hc,
      scaledSquare X (Y - n) x (y - 1) d hX hYm hd⟩
    · exact_mod_cast hn
    · simpa only [Int.natAbs_natCast] using hprimitive
  · rintro ⟨X, Y, N, hN, _, hA, hB, hC, hD⟩
    obtain ⟨A, hA⟩ := hA.exists_sq
    obtain ⟨B, hB⟩ := hB.exists_sq
    obtain ⟨C, hC⟩ := hC.exists_sq
    obtain ⟨D, hD⟩ := hD.exists_sq
    have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN.ne'
    let x : ℚ := (X : ℚ) / (N : ℚ)
    let y : ℚ := (Y : ℚ) / (N : ℚ)
    let a : ℚ := (A : ℚ) / (N : ℚ)
    let b : ℚ := (B : ℚ) / (N : ℚ)
    let c : ℚ := (C : ℚ) / (N : ℚ)
    let d : ℚ := (D : ℚ) / (N : ℚ)
    have unscale (U V R : ℤ) (h : U ^ 2 + V ^ 2 = R ^ 2) :
        ((U : ℚ) / (N : ℚ)) ^ 2 + ((V : ℚ) / (N : ℚ)) ^ 2 =
          ((R : ℚ) / (N : ℚ)) ^ 2 := by
      have hq : (U : ℚ) ^ 2 + (V : ℚ) ^ 2 = (R : ℚ) ^ 2 := by
        simpa only [Int.cast_add, Int.cast_pow] using congrArg (fun k : ℤ => (k : ℚ)) h
      simp only [div_pow, ← add_div, hq]
    have move (U : ℤ) : ((U - N : ℤ) : ℚ) / (N : ℚ) = (U : ℚ) / (N : ℚ) - 1 := by
      rw [Int.cast_sub, sub_div, div_self hNq]
    have ha : x ^ 2 + y ^ 2 = a ^ 2 := unscale X Y A hA
    have hb : (x - 1) ^ 2 + y ^ 2 = b ^ 2 := by
      simpa only [move] using unscale (X - N) Y B hB
    have hc : (x - 1) ^ 2 + (y - 1) ^ 2 = c ^ 2 := by
      simpa only [move] using unscale (X - N) (Y - N) C hC
    have hd : x ^ 2 + (y - 1) ^ 2 = d ^ 2 := by
      simpa only [move] using unscale X (Y - N) D hD
    refine ⟨a, b, c, d, ?_, ?_⟩
    · nlinarith only [ha, hb, hc, hd]
    · have hx : 1 + a ^ 2 - b ^ 2 = 2 * x := by
        nlinarith only [ha, hb]
      have hy : 1 + a ^ 2 - d ^ 2 = 2 * y := by
        nlinarith only [ha, hd]
      rw [hx, hy, ← ha]
      ring
