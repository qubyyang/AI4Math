import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.Goldbach.AnfSparseMissingDigit1CarryObstruction : (by
  classical
  let omitsDigit1 : ℕ → Prop := fun m =>
    ∀ j : ℕ, 10 ^ j ≤ m → (m / (10 ^ j)) % 10 ≠ 1
  exact
    ∀ k : ℕ, 1 ≤ k →
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        omitsDigit1 p ∧ omitsDigit1 q ∧ 2 * (10 ^ k) = p + q) := by
  dsimp only
  intro k _ h
  rcases h with ⟨p, q, hp, hq, hpDigit, hqDigit, hsum⟩
  have digitOne (m : ℕ) (hlo : 10 ^ k ≤ m) (hhi : m < 2 * 10 ^ k) :
      (m / (10 ^ k)) % 10 = 1 := by
    have hpos : 0 < (10 : ℕ) ^ k := Nat.pow_pos (by decide)
    have hlo' : 1 ≤ m / (10 ^ k) :=
      (Nat.le_div_iff_mul_le hpos).2 (by simpa using hlo)
    have hhi' : m / (10 ^ k) < 2 :=
      (Nat.div_lt_iff_lt_mul hpos).2 hhi
    have hquot : m / (10 ^ k) = 1 := by omega
    rw [hquot]
  rcases Classical.em (10 ^ k ≤ p) with hpGe | hpLt
  · exact hpDigit k hpGe (digitOne p hpGe (by have := hq.pos; omega))
  · have hqGe : 10 ^ k ≤ q := by omega
    exact hqDigit k hqGe (digitOne q hqGe (by have := hp.pos; omega))
