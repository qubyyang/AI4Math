import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeCovering : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i).natAbs + 2) - 1 = (e i).natAbs + 1 ∧ Nat.choose ((e i).natAbs + 2) 2 = 1 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 2) 2 : ℕ) : ℝ)) = 1 * (u.d : ℝ) + 2 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have hcoord := (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 (u := u) (e := e) he).2.1
  have hpoint (i : Fin u.d) :
      ((e i).natAbs + 2) - 1 = (e i).natAbs + 1 ∧
        Nat.choose ((e i).natAbs + 2) 2 = 1 + 2 * (e i).natAbs := by
    rcases hcoord i with hi | hi | hi <;> rw [hi] <;> decide
  refine ⟨hpoint, ?_⟩
  calc
    (∑ i : Fin u.d, (Nat.choose ((e i).natAbs + 2) 2 : ℝ)) =
        ∑ i : Fin u.d, (1 + 2 * ((e i).natAbs : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact_mod_cast (hpoint i).2
    _ = 1 * (u.d : ℝ) + 2 * (∑ i : Fin u.d, ((e i).natAbs : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
