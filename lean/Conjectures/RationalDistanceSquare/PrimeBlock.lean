import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.RationalDistanceSquare.PrimeBlock : (by
  classical
  exact ∀ M g k u v r s p e : ℕ, 0 < M → M = g * u * v → M = k * r * s →
    Nat.Coprime g k → Nat.Coprime u v → Nat.Coprime r s →
    u < v → r < s → 2 * v < 5 * u → 2 * s < 5 * r →
    Nat.Prime p → p ^ e ∣ M → 2 * (p ^ e) ^ 2 < 5 * M) := by
  classical
  intro M g k u v r s p e hM hg hk hgk huv hrs huv_lt hrs_lt huv_ratio hrs_ratio hp hdiv
  have choose_factor : ∀ {a b : ℕ}, Nat.Coprime a b → (¬ p ∣ a) ∨ (¬ p ∣ b) := by
    intro a b hab
    by_cases ha : p ∣ a
    · right
      intro hb
      apply hp.not_dvd_one
      rw [← hab.gcd_eq_one]
      exact Nat.dvd_gcd ha hb
    · exact Or.inl ha
  have cancel_factor : ∀ {a b : ℕ}, (¬ p ∣ a) → p ^ e ∣ a * b → p ^ e ∣ b := by
    intro a b ha hd
    exact (hp.coprime_pow_of_not_dvd (m := e) ha).symm.dvd_of_dvd_mul_left hd
  have bound : ∀ {c a b : ℕ}, M = c * a * b → (¬ p ∣ c) → Nat.Coprime a b →
      a < b → 2 * b < 5 * a → 2 * (p ^ e) ^ 2 < 5 * M := by
    intro c a b hm hc hab hab_lt hab_ratio
    have hc_pos : 0 < c := Nat.pos_of_ne_zero (by
      intro hzero
      simpa [hm, hzero] using hM)
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (by
      intro hzero
      simpa [hm, hzero] using hM)
    have hb_pos : 0 < b := lt_trans ha_pos hab_lt
    have hprod : p ^ e ∣ a * b :=
      cancel_factor hc (by simpa only [hm, Nat.mul_assoc] using hdiv)
    have hle : p ^ e ≤ b := by
      rcases choose_factor hab with ha | hb
      · exact Nat.le_of_dvd hb_pos (cancel_factor ha hprod)
      · have hrev : p ^ e ∣ b * a := by simpa only [Nat.mul_comm a b] using hprod
        exact (Nat.le_of_dvd ha_pos (cancel_factor hb hrev)).trans hab_lt.le
    calc
      2 * (p ^ e) ^ 2 ≤ 2 * b ^ 2 := by
        rw [pow_two, pow_two]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hle hle)
      _ < 5 * (a * b) := by
        simpa only [pow_two, Nat.mul_assoc] using
          (Nat.mul_lt_mul_of_pos_right hab_ratio hb_pos)
      _ ≤ 5 * M := by
        rw [hm, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left (a * b) hc_pos)
  rcases choose_factor hgk with hpg | hpk
  · exact bound hg hpg huv huv_lt huv_ratio
  · exact bound hk hpk hrs hrs_lt hrs_ratio
