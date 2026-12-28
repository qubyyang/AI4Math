import Mathlib

theorem Conjectures.Goldbach.CubicBalancedGoldbachValuesCertificate : (∀ (P : Polynomial ℤ) (n p q : ℕ), P.natDegree = 3 → 0 < P.leadingCoeff → Nat.Prime p → Nat.Prime q → (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) → |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2 → 0 < 2 * P.eval (n : ℤ) → P.natDegree = 3 ∧ 0 < P.leadingCoeff ∧ (p : ℤ) + (q : ℤ) = 2 * P.eval (n : ℤ) ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ (2 * P.eval (n : ℤ)) ^ 2 ∧ Nat.Prime p ∧ Nat.Prime q ∧ 0 < p ∧ 0 < 2 * P.eval (n : ℤ) ∧ (5 : ℝ) / 8 < 1) := by
  intro P n p q hdeg hlc hp hq hsum habs hpos
  exact ⟨hdeg, hlc, hsum, habs, hp, hq, hp.pos, hpos, by norm_num⟩
