import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeMatching : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.fib ((e i).natAbs + 3) = 2 + (e i).natAbs ∧ Nat.fib ((e i).natAbs + 4) = 3 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.fib ((e i).natAbs + 3) : ℕ) : ℝ)) = 2 * (u.d : ℝ) + (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have hcoords :=
    (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 (u := u) (e := e) he).2.1
  have hmatch (i : Fin u.d) :
      Nat.fib ((e i).natAbs + 3) = 2 + (e i).natAbs ∧
        Nat.fib ((e i).natAbs + 4) = 3 + 2 * (e i).natAbs := by
    rcases hcoords i with hi | hi | hi <;> rw [hi] <;> decide
  refine ⟨hmatch, ?_⟩
  calc
    (∑ i : Fin u.d, (Nat.fib ((e i).natAbs + 3) : ℝ)) =
        ∑ i : Fin u.d, (2 + ((e i).natAbs : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [(hmatch i).1, Nat.cast_add, Nat.cast_ofNat]
    _ = 2 * (u.d : ℝ) + ∑ i : Fin u.d, ((e i).natAbs : ℝ) := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, mul_comm]
