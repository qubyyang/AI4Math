import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Order

theorem Conjectures.RationalDistanceSquare.SignedCorner : (by
  classical
  exact ∀ P Q b c : ℤ, 0 < P → P < Q → Odd P → Odd Q → Int.gcd P Q = 1 →
    |b| = 4 * P ^ 2 - Q ^ 2 → c = 4 * Q ^ 2 - P ^ 2 →
    4 ∣ b + c → 3 ∣ b + c →
    b < 0 ∧ b = Q ^ 2 - 4 * P ^ 2 ∧ b + c = 5 * (Q ^ 2 - P ^ 2) ∧
    3 ∣ b ∧ 3 ∣ c ∧ 120 ∣ b + c) := by
  intro P Q b c _hPpos _hPQ hP hQ _hgcd habs hc h4 h3
  obtain ⟨p, hp⟩ := Int.eight_dvd_sq_sub_one_of_odd hP
  obtain ⟨q, hq⟩ := Int.eight_dvd_sq_sub_one_of_odd hQ
  have hbNeg : b < 0 := by
    by_contra hn
    have hbNonneg : 0 ≤ b := by omega
    have hbPos : b = 4 * P ^ 2 - Q ^ 2 := by
      simpa only [abs_of_nonneg hbNonneg] using habs
    obtain ⟨k, hk⟩ := h4
    have hImpossible : 4 * (k - 6 * (p + q)) = 6 := by omega
    omega
  rw [abs_of_neg hbNeg] at habs
  have hb : b = Q ^ 2 - 4 * P ^ 2 := by omega
  have hsum : b + c = 5 * (Q ^ 2 - P ^ 2) := by omega
  obtain ⟨k, hk⟩ := h3
  have hbThree : 3 ∣ b := by
    exact ⟨2 * k - 3 * (Q ^ 2 - P ^ 2) - P ^ 2, by omega⟩
  have hcThree : 3 ∣ c := by
    exact ⟨2 * k - 3 * (Q ^ 2 - P ^ 2) + Q ^ 2, by omega⟩
  have hsumForty : b + c = 40 * (q - p) := by omega
  exact ⟨hbNeg, hb, hsum, hbThree, hcThree, ⟨k - 13 * (q - p), by omega⟩⟩
