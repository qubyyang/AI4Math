import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

theorem Conjectures.MolsTen.ElboIdentity : (∀ (n : ℕ) (q w : Fin n → ℝ), (∀ i, 0 < q i) → (∀ i, 0 < w i) → ∑ i, q i = 1 → Real.log (∑ i, w i) = (∑ i, q i * Real.log (w i / q i)) + ∑ i, q i * Real.log ((∑ j, w j) * q i / w i)) := by
  intro n q w hq hw hqsum
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hempty
    have hzero : (∑ i, q i) = 0 := by rw [hempty, Finset.sum_empty]
    exact zero_ne_one (hzero.symm.trans hqsum)
  let total : ℝ := ∑ j, w j
  have htotal : total ≠ 0 := (Finset.sum_pos (fun i _ => hw i) huniv).ne'
  have hlog (i : Fin n) :
      Real.log (w i / q i) + Real.log (total * q i / w i) = Real.log total := by
    have hqi := (hq i).ne'
    have hwi := (hw i).ne'
    rw [← Real.log_mul (div_ne_zero hwi hqi) (div_ne_zero (mul_ne_zero htotal hqi) hwi)]
    rw [div_mul_div_comm, mul_left_comm (w i) total (q i), mul_comm (w i) (q i),
      mul_div_cancel_right₀ total (mul_ne_zero hqi hwi)]
  symm
  calc
    _ = ∑ i, (q i * Real.log (w i / q i) + q i * Real.log (total * q i / w i)) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ i, q i * Real.log total := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_add, hlog i]
    _ = Real.log total := by rw [← Finset.sum_mul, hqsum, one_mul]
