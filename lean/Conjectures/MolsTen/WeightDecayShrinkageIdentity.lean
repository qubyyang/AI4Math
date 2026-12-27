import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem Conjectures.MolsTen.WeightDecayShrinkageIdentity : (∀ (n : ℕ) (w : ℕ → ℝ) (a g : ℝ), 0 ≤ a → a ≤ 1 → (∀ k, k < n → w (k + 1) = a * w k - g) → w n = a ^ n * w 0 - g * ∑ i ∈ Finset.range n, a ^ i ∧ (1 - a) * ∑ i ∈ Finset.range n, a ^ i = 1 - a ^ n ∧ 0 ≤ a ^ n ∧ a ^ n ≤ 1) := by
  intro n w a g ha₀ ha₁ step
  refine ⟨?_, mul_neg_geom_sum a n, pow_nonneg ha₀ n, pow_le_one₀ ha₀ ha₁⟩
  revert step
  induction n with
  | zero =>
      intro _
      simp
  | succ n ih =>
      intro step
      have previous := ih (fun k hk => step k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      rw [step n (Nat.lt_succ_self n), previous, geom_sum_succ, pow_succ]
      ring
