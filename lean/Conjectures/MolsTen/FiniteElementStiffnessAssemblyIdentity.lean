import Mathlib

theorem Conjectures.MolsTen.FiniteElementStiffnessAssemblyIdentity : (∀ (e n : ℕ) (A : Fin e → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (M : ℝ), (∀ t i j, 0 ≤ A t i j) → (∀ t i j, A t i j ≤ M) → ∑ i, ∑ j, ∑ t, A t i j = ∑ t, ∑ i, ∑ j, A t i j ∧ ∑ i, (∑ t, A t i i) * x i ^ 2 = ∑ t, ∑ i, A t i i * x i ^ 2 ∧ 0 ≤ ∑ t, ∑ i, A t i i * x i ^ 2 ∧ ∑ t, ∑ i, ∑ j, A t i j ≤ e * n * n * M ∧ ∑ i, ∑ j, (∑ t, A t i j) * (x i * x j) = ∑ t, ∑ i, ∑ j, A t i j * (x i * x j)) := by
  intro e n A x M h0 hM
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  · simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  · exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => mul_nonneg (h0 t i i) (sq_nonneg _)
  · calc ∑ t : Fin e, ∑ i : Fin n, ∑ j : Fin n, A t i j
        ≤ ∑ _t : Fin e, ∑ _i : Fin n, ∑ _j : Fin n, M :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM t i j
      _ = e * n * n * M := by simp; ring
  · simp_rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
