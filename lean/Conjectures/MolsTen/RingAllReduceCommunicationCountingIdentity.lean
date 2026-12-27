import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.MolsTen.RingAllReduceCommunicationCountingIdentity : (∀ (p S : ℝ), 2 ≤ p → 0 ≤ S → 2 * (p - 1) * (S / p) = 2 * S - 2 * S / p ∧ p * (2 * (p - 1) * (S / p)) = 2 * (p - 1) * S ∧ (S ≠ 0 → 2 * (p - 1) * (S / p) / S = 2 * (p - 1) / p) ∧ 2 * (p - 1) * (S / p) ≤ 2 * S) := by
  intro p S hp hS
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hcount : 2 * (p - 1) * (S / p) = 2 * S - 2 * S / p := by
    field_simp [hp_ne] <;> ring
  refine ⟨hcount, ?_, ?_, ?_⟩
  · field_simp [hp_ne] <;> ring
  · intro hS_ne
    field_simp [hp_ne, hS_ne] <;> ring
  · rw [hcount]
    exact sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) hS) hp_pos.le)
