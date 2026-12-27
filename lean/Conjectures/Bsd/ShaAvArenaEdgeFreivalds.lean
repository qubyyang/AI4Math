import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeFreivalds : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, 82 * ((e i).natAbs + 81) = 6642 + 82 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 244) 2 = 29646 + 244 * (e i).natAbs) ∧ (∑ i, ((82 * ((e i).natAbs + 81) : ℕ) : ℝ)) = 6642 * (u.d : ℝ) + 82 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e h
  have htri : ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 h).2.1
  refine ⟨fun i => ?_, ?_⟩
  · rcases htri i with hi | hi | hi <;> simp [hi, Nat.choose_two_right] <;> norm_num
  · push_cast
    simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    ring
