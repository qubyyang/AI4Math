import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeCatalan : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose (2 * ((e i).natAbs + 1)) ((e i).natAbs + 1) / ((e i).natAbs + 2) = 1 + (e i).natAbs ∧ Nat.choose (2 * ((e i).natAbs + 2)) ((e i).natAbs + 2) / ((e i).natAbs + 3) = 2 + 3 * (e i).natAbs) ∧ (∑ i, ((Nat.choose (2 * ((e i).natAbs + 2)) ((e i).natAbs + 2) / ((e i).natAbs + 3) : ℕ) : ℝ)) = 2 * (u.d : ℝ) + 3 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have hcoord : ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 (u := u) (e := e) he).2.1
  have hpoint (i : Fin u.d) :
      Nat.choose (2 * ((e i).natAbs + 1)) ((e i).natAbs + 1) / ((e i).natAbs + 2) =
        1 + (e i).natAbs ∧
      Nat.choose (2 * ((e i).natAbs + 2)) ((e i).natAbs + 2) / ((e i).natAbs + 3) =
        2 + 3 * (e i).natAbs := by
    rcases hcoord i with hi | hi | hi <;> rw [hi] <;> decide
  refine ⟨hpoint, ?_⟩
  calc
    _ = ∑ i : Fin u.d, (2 + 3 * ((e i).natAbs : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(hpoint i).2]
      push_cast
      <;> norm_num
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
