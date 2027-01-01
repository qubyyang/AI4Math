import Mathlib

theorem Conjectures.Goldbach.R32OrderedPrimePairWindow : (∀ n x y : ℕ,
  Even n → x ≤ y → Nat.Prime x → Nat.Prime y → x + y = n →
  2 ≤ x ∧ 2 ≤ y ∧ 4 ≤ n ∧ 2 * x ≤ n ∧ n ≤ 2 * y ∧ x ≤ n ∧ y ≤ n ∧ x + y = n) := by
  intro n x y _ hxy hx hy hsum
  have hx2 : 2 ≤ x := hx.two_le
  have hy2 : 2 ≤ y := hy.two_le
  refine ⟨hx2, hy2, ?_, ?_, ?_, ?_, ?_, hsum⟩
  all_goals omega
