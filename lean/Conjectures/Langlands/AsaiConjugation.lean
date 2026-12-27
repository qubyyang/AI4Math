import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-- The tensor-factor swap in the manuscript's unitary descent calculation.
On pure tensors the swap exchanges the two operators, and the intertwining
identity moves `A` through `B` on the original first factor.

Manuscript: https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/08-unitary-descent/paper.md
-/
theorem Conjectures.Langlands.AsaiConjugation : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) (S : Module.End ℂ (TensorProduct ℂ V V)), (∀ x y : V, S (TensorProduct.tmul ℂ x y)=TensorProduct.tmul ℂ y (A x)) → ∀ B C D : Module.End ℂ V, A*B=D*A → S*(TensorProduct.map B C)=(TensorProduct.map C D)*S) := by
  intro V _ _ A S hS B C D hAB
  apply TensorProduct.ext'
  intro x y
  have hx : A (B x) = D (A x) := by
    simpa only [Module.End.mul_apply] using
      congrArg (fun f : Module.End ℂ V => f x) hAB
  simp only [Module.End.mul_apply, TensorProduct.map_tmul, hS, hx]
