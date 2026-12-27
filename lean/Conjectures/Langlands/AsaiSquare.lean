import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-- The Asai-square computation in the unitary descent manuscript follows by
applying the switch twice on pure tensors and extending by linearity. -/
theorem Conjectures.Langlands.AsaiSquare : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) (S : Module.End ℂ (TensorProduct ℂ V V)), (∀ x y : V, S (TensorProduct.tmul ℂ x y)=TensorProduct.tmul ℂ y (A x)) → S^2=TensorProduct.map A A) := by
  intro V _ _ A S hS
  rw [pow_two]
  apply TensorProduct.ext'
  intro x y
  change S (S (TensorProduct.tmul ℂ x y)) = TensorProduct.map A A (TensorProduct.tmul ℂ x y)
  rw [hS x y, hS y (A x), TensorProduct.map_tmul]
