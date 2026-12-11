import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AnfHlpowerSquareTargetCriterion : (by
  classical
  exact
    ∀ k : ℕ, 2 ≤ k →
      ((∃ p m : ℕ, p.Prime ∧ k ^ 2 = p + m ^ 2) ↔ (2 * k - 1).Prime)) := by
  intro k hk
  constructor
  · rintro ⟨p, m, hp, hkm⟩
    have hmk : m < k := by
      by_contra hge
      have hle : k ≤ m := Nat.le_of_not_lt hge
      have hpow : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hle 2
      have hp0 : 0 < p := hp.pos
      omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, k = m + d := ⟨k - m, by omega⟩
    have hfac : p = d * (k + m) := by
      have hmul : k ^ 2 = m ^ 2 + d * (k + m) := by
        rw [hd]
        ring
      omega
    have hbig : 1 < k + m := by omega
    rcases hp.eq_one_or_self_of_dvd (k + m) ⟨d, by rw [hfac, mul_comm]⟩ with h1 | hself
    · omega
    · have hd1 : d = 1 := by
        have hpos : 0 < k + m := by omega
        have hmul1 : d * (k + m) = 1 * (k + m) := by
          rw [← hfac, hself, one_mul]
        exact Nat.eq_of_mul_eq_mul_right hpos hmul1
      have hpeq : p = 2 * k - 1 := by omega
      rwa [← hpeq]
  · intro hp
    refine ⟨2 * k - 1, k - 1, hp, ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
    have hsub1 : r + 1 - 1 = r := by omega
    have hsub2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    rw [hsub1, hsub2]
    ring
