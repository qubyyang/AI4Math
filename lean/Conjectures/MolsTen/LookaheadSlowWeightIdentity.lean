import Mathlib

theorem Conjectures.MolsTen.LookaheadSlowWeightIdentity : (∀ (slow fast alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 → slow + alpha * (fast - slow) = (1 - alpha) * slow + alpha * fast ∧ (slow + alpha * (fast - slow)) - fast = (1 - alpha) * (slow - fast) ∧ (slow = fast → slow + alpha * (fast - slow) = slow) ∧ (slow ≤ fast → slow ≤ slow + alpha * (fast - slow) ∧ slow + alpha * (fast - slow) ≤ fast)) := by
  intro slow fast alpha h0 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · intro hs
    rw [hs]
    ring
  · intro hle
    constructor
    · have h : 0 ≤ alpha * (fast - slow) := mul_nonneg h0 (sub_nonneg.mpr hle)
      linarith
    · have h : 0 ≤ (1 - alpha) * (fast - slow) := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hle)
      nlinarith
