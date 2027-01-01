import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.RationalDistanceSquare.CoveredPrimes : (by
  classical
  exact ∀ (p q a d : ℕ) (h b c t : ℤ), Nat.Prime p → Nat.Prime q →
    h = (p : ℤ) ^ a * (q : ℤ) ^ d → t = b + c - h →
    Nat.gcd (Int.gcd h b) c.natAbs = 1 →
    ((p : ℤ) ∣ b ∨ (p : ℤ) ∣ c) → ((q : ℤ) ∣ b ∨ (q : ℤ) ∣ c) →
    Int.gcd h (b + c) = 1 ∧ Int.gcd h t = 1) := by
  intro p q a d h b c t hp hq hh ht hthree hpcover hqcover
  have habs : h.natAbs = p ^ a * q ^ d := by
    simp only [hh, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have gcd_eq_one (x : ℤ)
      (hsum : ∀ r : ℕ, (r : ℤ) ∣ h → (r : ℤ) ∣ x → (r : ℤ) ∣ b + c) :
      Int.gcd h x = 1 := by
    by_contra hne
    obtain ⟨r, hr, hrgcd⟩ := Nat.exists_prime_and_dvd hne
    rw [Int.gcd_def] at hrgcd
    have hrh : r ∣ h.natAbs := dvd_trans hrgcd (Nat.gcd_dvd_left _ _)
    have hrx : r ∣ x.natAbs := dvd_trans hrgcd (Nat.gcd_dvd_right _ _)
    have hrpow : r ∣ p ^ a * q ^ d := by
      simpa only [habs] using hrh
    have hrcover : (r : ℤ) ∣ b ∨ (r : ℤ) ∣ c := by
      rcases hr.dvd_mul.mp hrpow with hrp | hrq
      · rw [Nat.prime_eq_prime_of_dvd_pow hr hp hrp]
        exact hpcover
      · rw [Nat.prime_eq_prime_of_dvd_pow hr hq hrq]
        exact hqcover
    have hrs : (r : ℤ) ∣ b + c := hsum r (Int.natCast_dvd.mpr hrh) (Int.natCast_dvd.mpr hrx)
    have hboth : (r : ℤ) ∣ b ∧ (r : ℤ) ∣ c := by
      rcases hrcover with hrb | hrc
      · exact ⟨hrb, (Int.dvd_add_right hrb).mp hrs⟩
      · exact ⟨(Int.dvd_add_left hrc).mp hrs, hrc⟩
    have hrthree : r ∣ Nat.gcd (Int.gcd h b) c.natAbs := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd (Nat.dvd_gcd hrh (Int.natCast_dvd.mp hboth.1))
        (Int.natCast_dvd.mp hboth.2)
    rw [hthree] at hrthree
    exact hr.not_dvd_one hrthree
  refine ⟨gcd_eq_one (b + c) (fun _ _ hrs => hrs), gcd_eq_one t ?_⟩
  intro r hrh hrt
  simpa only [ht, sub_add_cancel] using (Int.dvd_add hrt hrh)
