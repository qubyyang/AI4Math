import Mathlib

theorem Conjectures.MolsTen.MixtureOfExpertsRoutingCountingBound : (∀ (T k E cap assign : ℕ), 0 < T → k ≤ E → assign = T * k → assign ≤ E * cap → k ≤ assign ∧ assign ≤ T * E ∧ assign ≤ E * cap ∧ assign + (E * cap - assign) = E * cap) := by
  intro T k E cap assign hT hkE hassign hcap
  refine ⟨?_, ?_, hcap, ?_⟩
  · rw [hassign]
    calc
      k = 1 * k := (one_mul k).symm
      _ ≤ T * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hT)
  · rw [hassign]
    exact Nat.mul_le_mul_left T hkE
  · rw [Nat.add_comm]
    exact Nat.sub_add_cancel hcap
