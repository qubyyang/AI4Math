import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

theorem Conjectures.MolsTen.LittleLawOccupancyCounting : (∀ (m T : ℕ) (a d : Fin m → ℕ), ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i => a i ≤ t ∧ t < d i)).card = ∑ i, (Finset.range T |>.filter (fun t => a i ≤ t ∧ t < d i)).card) := by
  intro m T a d
  simp only [Finset.card_filter]
  exact Finset.sum_comm
