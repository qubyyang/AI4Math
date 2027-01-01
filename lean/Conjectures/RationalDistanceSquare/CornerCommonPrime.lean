import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

theorem Conjectures.RationalDistanceSquare.CornerCommonPrime : (by
  classical
  exact ∀ (p : ℕ) (h b c t : ℤ), Nat.Prime p → t = b + c - h →
    Nat.gcd (Int.gcd h b) c.natAbs = 1 →
    (p : ℤ) ∣ h → (p : ℤ) ∣ b → IsSquare (t ^ 2 + c ^ 2) →
    IsSquare (2 : ZMod p)) := by
  intro p h b c t hp ht hg hh hb hs
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have dvdNatAbs (x : ℤ) (hx : (p : ℤ) ∣ x) : p ∣ x.natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hx)
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro hc
    have hcd := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc
    have hgd : p ∣ Int.gcd h b := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd (dvdNatAbs h hh) (dvdNatAbs b hb)
    have hd := Nat.dvd_gcd hgd (dvdNatAbs c hcd)
    rw [hg] at hd
    exact hp.ne_one (Nat.dvd_one.mp hd)
  have hh0 := (ZMod.intCast_zmod_eq_zero_iff_dvd h p).mpr hh
  have hb0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hb
  have ht0 : (t : ZMod p) = (c : ZMod p) := by
    rw [ht, Int.cast_sub, Int.cast_add, hb0, hh0, zero_add, sub_zero]
  obtain ⟨r, hr⟩ := hs
  have hz : (c : ZMod p) ^ 2 + (c : ZMod p) ^ 2 = (r : ZMod p) * (r : ZMod p) := by
    have hcast := congrArg (fun x : ℤ => (x : ZMod p)) hr
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_mul, ht0] using hcast
  refine ⟨(r : ZMod p) * (c : ZMod p)⁻¹, ?_⟩
  calc
    (2 : ZMod p) = 2 * (((c : ZMod p) * (c : ZMod p)⁻¹) *
        ((c : ZMod p) * (c : ZMod p)⁻¹)) := by
      simp only [mul_inv_cancel₀ hc0, mul_one]
    _ = ((c : ZMod p) ^ 2 + (c : ZMod p) ^ 2) *
        ((c : ZMod p)⁻¹ * (c : ZMod p)⁻¹) := by ring
    _ = _ := by
      rw [hz]
      ring
