import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic

open scoped BigOperators

theorem Conjectures.MolsTen.PagerankStationaryConservationIdentity : (∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (r v : Fin n → ℝ) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i j, 0 ≤ P i j) → (∀ j, ∑ i, P i j = 1) → (∀ i, 0 ≤ r i) → ∑ i, r i = 1 → (∀ i, 0 ≤ v i) → ∑ i, v i = 1 → ∑ i, ((1 - d) * v i + d * ∑ j, P i j * r j) = 1 ∧ (∀ i, 0 ≤ (1 - d) * v i + d * ∑ j, P i j * r j) ∧ ∑ i, ∑ j, P i j * r j = 1) := by
  intro n P r v d hd0 hd1 hP hcols hr hrsum hv hvsum
  have hmass : (∑ i, ∑ j, P i j * r j) = 1 := by
    calc
      (∑ i, ∑ j, P i j * r j) = ∑ j, ∑ i, P i j * r j := Finset.sum_comm
      _ = ∑ j, r j := by simp only [← Finset.sum_mul, hcols, one_mul]
      _ = 1 := hrsum
  refine ⟨?_, ?_, hmass⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hvsum, hmass, mul_one,
      sub_add_cancel]
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd1) (hv i))
      (mul_nonneg hd0 (Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hr j)))
