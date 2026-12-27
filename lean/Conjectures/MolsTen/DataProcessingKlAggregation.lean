import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

open scoped BigOperators

theorem Conjectures.MolsTen.DataProcessingKlAggregation : (∀ (n m : ℕ) (f : Fin n → Fin m) (p q : Fin n → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → ∑ j, (∑ i ∈ Finset.univ.filter (fun i => f i = j), p i) * Real.log ((∑ i ∈ Finset.univ.filter (fun i => f i = j), p i) / (∑ i ∈ Finset.univ.filter (fun i => f i = j), q i)) ≤ ∑ i, p i * Real.log (p i / q i)) := by
  intro n m f p q hp hq
  have fiber_bound (s : Finset (Fin n)) :
      (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
        ∑ i ∈ s, p i * Real.log (p i / q i) := by
    by_cases hs : s.Nonempty
    · let a := (∑ i ∈ s, p i) / (∑ i ∈ s, q i)
      change (∑ i ∈ s, p i) * Real.log a ≤ ∑ i ∈ s, p i * Real.log (p i / q i)
      have hP : 0 < ∑ i ∈ s, p i := Finset.sum_pos (fun i _ => hp i) hs
      have hQ : 0 < ∑ i ∈ s, q i := Finset.sum_pos (fun i _ => hq i) hs
      have ha : 0 < a := div_pos hP hQ
      have hcancel : a * (∑ i ∈ s, q i) = ∑ i ∈ s, p i :=
        div_mul_cancel₀ _ hQ.ne'
      have hterm (i : Fin n) :
          p i * Real.log a - p i * Real.log (p i / q i) ≤ a * q i - p i := by
        have hlog : Real.log (a * q i / p i) = Real.log a - Real.log (p i / q i) := by
          rw [Real.log_div (mul_ne_zero ha.ne' (hq i).ne') (hp i).ne',
            Real.log_mul ha.ne' (hq i).ne', Real.log_div (hp i).ne' (hq i).ne']
          abel
        calc
          p i * Real.log a - p i * Real.log (p i / q i) =
              p i * Real.log (a * q i / p i) := by rw [hlog, mul_sub]
          _ ≤ p i * (a * q i / p i - 1) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (mul_pos ha (hq i)) (hp i))) (hp i).le
          _ = a * q i - p i := by
            rw [mul_sub, mul_one, mul_comm (p i) (a * q i / p i), div_mul_cancel₀ _ (hp i).ne']
      have hsum := Finset.sum_le_sum (s := s) (fun i _ => hterm i)
      simp only [Finset.sum_sub_distrib] at hsum
      rw [← Finset.sum_mul, ← Finset.mul_sum, hcancel, sub_self] at hsum
      exact sub_nonpos.mp hsum
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  calc
    _ ≤ ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (fun i => f i = j),
        p i * Real.log (p i / q i) :=
      Finset.sum_le_sum (fun j _ => fiber_bound (Finset.univ.filter (fun i => f i = j)))
    _ = _ := Finset.sum_fiberwise Finset.univ f (fun i => p i * Real.log (p i / q i))
