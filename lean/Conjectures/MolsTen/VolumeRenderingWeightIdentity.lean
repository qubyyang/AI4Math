import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.MolsTen.VolumeRenderingWeightIdentity : (∀ (a1 a2 a3 : ℝ), 0 ≤ a1 → a1 ≤ 1 → 0 ≤ a2 → a2 ≤ 1 → 0 ≤ a3 → a3 ≤ 1 → a1 + (1 - a1) * a2 + (1 - a1) * (1 - a2) * a3 + (1 - a1) * (1 - a2) * (1 - a3) = 1 ∧ 0 ≤ (1 - a1) * a2 ∧ (1 - a1) * a2 ≤ 1 ∧ 0 ≤ (1 - a1) * (1 - a2) * (1 - a3)) := by
  intro a1 a2 a3 ha1 ha1' ha2 ha2' _ha3 ha3'
  have h1 : 0 ≤ 1 - a1 := sub_nonneg.mpr ha1'
  have h2 : 0 ≤ 1 - a2 := sub_nonneg.mpr ha2'
  have h3 : 0 ≤ 1 - a3 := sub_nonneg.mpr ha3'
  have h1le : 1 - a1 ≤ 1 := sub_le_self 1 ha1
  refine ⟨?_, mul_nonneg h1 ha2, ?_, mul_nonneg (mul_nonneg h1 h2) h3⟩
  · ring
  · calc
      (1 - a1) * a2 ≤ 1 * a2 := mul_le_mul_of_nonneg_right h1le ha2
      _ ≤ 1 := by simpa only [one_mul] using ha2'
