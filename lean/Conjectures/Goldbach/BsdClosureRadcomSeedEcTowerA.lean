import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomSeedEcTowerA : (by classical exact ∀ {α : Type*} (s : Finset α) (x : α → Quaternion ℝ) (K : α → Subring (Quaternion ℝ)) (D : Submonoid ℕ), (∀ i ∈ s, ∃ m ∈ D, m • x i ∈ K i) → ∃ n ∈ D, ∀ i ∈ s, n • x i ∈ K i) := by
  intro α s x K D h
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, D.one_mem, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨m, hmD, hmx⟩ := h a (Finset.mem_insert_self a t)
    obtain ⟨n, hnD, hnx⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨m * n, D.mul_mem hmD hnD, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · rw [mul_comm, mul_smul]
      exact nsmul_mem hmx n
    · rw [mul_smul]
      exact nsmul_mem (hnx i hit) m
