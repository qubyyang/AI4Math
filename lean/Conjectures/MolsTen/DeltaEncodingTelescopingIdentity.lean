import Mathlib

theorem Conjectures.MolsTen.DeltaEncodingTelescopingIdentity : (∀ (n : ℕ) (x : ℕ → ℝ), ∑ i ∈ Finset.range n, (x (i + 1) - x i) = x n - x 0 ∧ ∑ i ∈ Finset.range n, (x i - x (i + 1)) = x 0 - x n ∧ ((∀ i, x i ≤ x (i + 1)) → x 0 ≤ x n)) := by
  intro n x
  refine ⟨?_, ?_, ?_⟩
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · intro h
    induction n with
    | zero => exact le_rfl
    | succ m ih => exact ih.trans (h m)
