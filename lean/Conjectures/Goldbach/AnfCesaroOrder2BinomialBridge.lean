import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

private theorem cesaro_order1 (f : ℕ → ℝ) (k : ℕ) :
    (Finset.Icc 1 k).sum (fun n => f n * ((k : ℝ) - (n : ℝ) + 1)) =
      (Finset.Icc 1 k).sum (fun m => (Finset.Icc 1 m).sum f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, hIcc, Finset.sum_insert hnot]
    have hsplit : (Finset.Icc 1 k).sum (fun n => f n * (((k + 1 : ℕ) : ℝ) - (n : ℝ) + 1)) =
        (Finset.Icc 1 k).sum (fun n => f n * ((k : ℝ) - (n : ℝ) + 1)) +
        (Finset.Icc 1 k).sum f := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      ring
    rw [hsplit, ih]
    push_cast
    ring

private theorem cesaro_order2 (f : ℕ → ℝ) (X : ℕ) :
    (Finset.Icc 1 X).sum (fun n =>
        f n * ((X : ℝ) - (n : ℝ)) * ((X : ℝ) - (n : ℝ) + 1)) =
      2 * (Finset.Icc 1 (X - 1)).sum (fun k =>
        (Finset.Icc 1 k).sum (fun m => (Finset.Icc 1 m).sum f)) := by
  induction X with
  | zero => simp
  | succ X ih =>
    cases X with
    | zero => simp
    | succ X =>
      have hIcc1 : Finset.Icc 1 (X + 2) = insert (X + 2) (Finset.Icc 1 (X + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : X + 2 ∉ Finset.Icc 1 (X + 1) := by simp
      have hIcc2 : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : X + 1 ∉ Finset.Icc 1 X := by simp
      have hsub1 : X + 1 + 1 - 1 = X + 1 := by omega
      have hsub2 : X + 1 - 1 = X := by omega
      rw [hsub1]
      rw [hsub2] at ih
      rw [hIcc1, Finset.sum_insert hnot1]
      have htop : f (X + 2) * (((X + 2 : ℕ) : ℝ) - ((X + 2 : ℕ) : ℝ)) *
          (((X + 2 : ℕ) : ℝ) - ((X + 2 : ℕ) : ℝ) + 1) = 0 := by ring
      rw [htop, zero_add]
      have hsplit :
          (Finset.Icc 1 (X + 1)).sum (fun n =>
            f n * (((X + 2 : ℕ) : ℝ) - (n : ℝ)) * (((X + 2 : ℕ) : ℝ) - (n : ℝ) + 1)) =
          (Finset.Icc 1 (X + 1)).sum (fun n =>
            f n * (((X + 1 : ℕ) : ℝ) - (n : ℝ)) * (((X + 1 : ℕ) : ℝ) - (n : ℝ) + 1)) +
          2 * (Finset.Icc 1 (X + 1)).sum (fun n =>
            f n * (((X + 1 : ℕ) : ℝ) - (n : ℝ) + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast
        ring
      rw [hsplit, ih, cesaro_order1 f (X + 1)]
      conv_rhs => rw [hIcc2, Finset.sum_insert hnot2]
      ring

theorem Conjectures.Goldbach.AnfCesaroOrder2BinomialBridge : (by
  classical
  exact
    ∀ (f : ℕ → ℝ) (X : ℕ), 2 ≤ X →
      (Finset.Icc 1 X).sum (fun n =>
        f n * ((X : ℝ) - (n : ℝ)) * ((X : ℝ) - (n : ℝ) + 1)) =
      2 * (Finset.Icc 1 (X - 1)).sum (fun k =>
        (Finset.Icc 1 k).sum (fun m => (Finset.Icc 1 m).sum f))) := by
  intro f X _
  exact cesaro_order2 f X
