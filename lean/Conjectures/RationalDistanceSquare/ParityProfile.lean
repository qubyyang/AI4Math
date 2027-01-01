import Mathlib.Algebra.Group.Even
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.IntervalCases

theorem Conjectures.RationalDistanceSquare.ParityProfile : (by
  classical
  exact ∀ X Y N : ℤ,
    Nat.gcd (Int.gcd X Y) N.natAbs = 1 →
    (IsSquare (X ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + (Y - N) ^ 2) ∧
      IsSquare (X ^ 2 + (Y - N) ^ 2)) →
    4 ∣ N ∧ ((4 ∣ X ∧ ¬ 2 ∣ Y) ∨ (4 ∣ Y ∧ ¬ 2 ∣ X))) := by
  intro X Y N hgcd ⟨h00, h10, h11, h01⟩
  have residues (a : ℤ) :
      (a ^ 2 % 8 = 0 ∧ a % 4 = 0) ∨
      (a ^ 2 % 8 = 1 ∧ a % 2 = 1) ∨
      (a ^ 2 % 8 = 4 ∧ a % 4 = 2) := by
    have lower : 0 ≤ a % 8 := Int.emod_nonneg a (by decide)
    have upper : a % 8 < 8 := Int.emod_lt_of_pos a (by decide)
    have modFour : (a % 8) % 4 = a % 4 :=
      Int.emod_emod_of_dvd a (by decide)
    have modTwo : (a % 8) % 2 = a % 2 :=
      Int.emod_emod_of_dvd a (by decide)
    rw [pow_two, Int.mul_emod, ← modFour, ← modTwo]
    interval_cases (a % 8) using lower, upper <;> norm_num
  have oddLeg (a b : ℤ) (ha : ¬ 2 ∣ a) (hs : IsSquare (a ^ 2 + b ^ 2)) :
      (4 : ℤ) ∣ b := by
    have haOne : a ^ 2 % 8 = 1 := by
      rw [Int.dvd_iff_emod_eq_zero] at ha
      have modTwo : (a % 4) % 2 = a % 2 := Int.emod_emod_of_dvd a (by decide)
      rcases residues a with h | h | h
      · exact (ha (by rw [← modTwo, h.2] <;> decide)).elim
      · exact h.1
      · exact (ha (by rw [← modTwo, h.2] <;> decide)).elim
    obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
    have hmod := congrArg (fun z : ℤ => z % 8) hr
    change (a ^ 2 + b ^ 2) % 8 = r ^ 2 % 8 at hmod
    rw [Int.add_emod, haOne] at hmod
    rw [Int.dvd_iff_emod_eq_zero]
    rcases residues b with hb | hb | hb
    · exact hb.2
    · rcases residues r with hr | hr | hr <;> norm_num [hb.1, hr.1] at hmod
    · rcases residues r with hr | hr | hr <;> norm_num [hb.1, hr.1] at hmod
  have paired (a b : ℤ) (ha : ¬ 2 ∣ a)
      (hs : IsSquare (a ^ 2 + b ^ 2)) (hs' : IsSquare (a ^ 2 + (b - N) ^ 2)) :
      (4 : ℤ) ∣ N ∧ (4 : ℤ) ∣ b := by
    have hb := oddLeg a b ha hs
    have hb' := oddLeg a (b - N) ha hs'
    exact ⟨by simpa only [sub_sub_cancel] using Int.dvd_sub hb hb', hb⟩
  by_cases hx : (2 : ℤ) ∣ X
  · by_cases hy : (2 : ℤ) ∣ Y
    · have hn : (2 : ℤ) ∣ N := by
        by_cases hx' : (2 : ℤ) ∣ X - N
        · simpa only [sub_sub_cancel] using Int.dvd_sub hx hx'
        · exact Int.dvd_trans (by decide : (2 : ℤ) ∣ 4) (paired (X - N) Y hx' h10 h11).1
      have h : (2 : ℕ) ∣ Nat.gcd (Int.gcd X Y) N.natAbs :=
        Nat.dvd_gcd (Int.dvd_gcd (c := 2) hx hy) ((Int.natCast_dvd (m := 2)).mp hn)
      rw [hgcd] at h
      exact ((by decide : ¬ (2 : ℕ) ∣ 1) h).elim
    · obtain ⟨hn, hxFour⟩ := paired Y X hy
        (by simpa only [add_comm] using h00) (by simpa only [add_comm] using h10)
      exact ⟨hn, Or.inl ⟨hxFour, hy⟩⟩
  · obtain ⟨hn, hyFour⟩ := paired X Y hx h00 h01
    exact ⟨hn, Or.inr ⟨hyFour, hx⟩⟩
