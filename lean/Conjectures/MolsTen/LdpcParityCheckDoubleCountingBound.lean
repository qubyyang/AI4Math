import Mathlib

theorem Conjectures.MolsTen.LdpcParityCheckDoubleCountingBound : (∀ (n m : ℕ) (A : Fin n → Fin m → ℝ) (r c : ℝ), (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ 1) → (∀ i, ∑ j, A i j ≤ r) → (∀ j, ∑ i, A i j ≤ c) → ∑ i, ∑ j, A i j = ∑ j, ∑ i, A i j ∧ ∑ i, ∑ j, A i j ≤ n * r ∧ ∑ i, ∑ j, A i j ≤ m * c ∧ 0 ≤ ∑ i, ∑ j, A i j) := by
  intro n m A r c h0 _h1 hr hc
  refine ⟨Finset.sum_comm, ?_, ?_, ?_⟩
  · calc
      ∑ i, ∑ j, A i j ≤ ∑ _i : Fin n, r := Finset.sum_le_sum fun i _ => hr i
      _ = n * r := by simp
  · calc
      ∑ i, ∑ j, A i j = ∑ j, ∑ i, A i j := Finset.sum_comm
      _ ≤ ∑ _j : Fin m, c := Finset.sum_le_sum fun j _ => hc j
      _ = m * c := by simp
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 i j
