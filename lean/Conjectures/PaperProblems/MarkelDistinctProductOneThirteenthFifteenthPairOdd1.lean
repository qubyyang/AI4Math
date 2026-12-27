import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctProductOneThirteenthFifteenthPairOdd1 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {p : G × G // p.1 ^ 13 = 1 ∧ p.2 ^ 15 = 1 ∧ p.1 * p.2 = 1}) ∧ 1 ≤ Nat.card {p : G × G // p.1 ^ 13 = 1 ∧ p.2 ^ 15 = 1 ∧ p.1 * p.2 = 1}) := by
  intro G _ _ _ _
  have hcard : Nat.card {p : G × G // p.1 ^ 13 = 1 ∧ p.2 ^ 15 = 1 ∧ p.1 * p.2 = 1} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨(1, 1), by simp⟩, ?_⟩
    rintro ⟨⟨a, b⟩, h13, h15, hmul⟩
    have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have ha15 : a ^ 15 = 1 := by
      rw [hb, inv_pow, inv_eq_one] at h15
      exact h15
    have ha2 : a ^ 2 = 1 := by
      have : a ^ 13 * a ^ 2 = a ^ 15 := by rw [← pow_add]
      rw [h13, one_mul, ha15] at this
      exact this
    have ha : a = 1 := by
      have : (a ^ 2) ^ 6 * a = a ^ 13 := by rw [← pow_mul, ← pow_succ]
      rw [ha2, one_pow, one_mul, h13] at this
      exact this
    subst ha
    simp at hb
    subst hb
    rfl
  rw [hcard]
  exact ⟨odd_one, le_rfl⟩
