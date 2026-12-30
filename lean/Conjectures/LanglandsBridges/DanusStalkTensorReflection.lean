import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

theorem Conjectures.LanglandsBridges.DanusStalkTensorReflection : (by
  classical
  exact
    ∀ (k U V W : Type) [Field k] [AddCommGroup U] [Module k U] [Nontrivial U]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (f : V →ₗ[k] W),
      let T := TensorProduct.map (LinearMap.id : U →ₗ[k] U) f
      (Function.Injective T ↔ Function.Injective f) ∧
        (Function.Surjective T ↔ Function.Surjective f)) := by
  intro k U V W _ _ _ _ _ _ _ _ f
  change (Function.Injective (f.lTensor U) ↔ Function.Injective f) ∧
    (Function.Surjective (f.lTensor U) ↔ Function.Surjective f)
  exact ⟨Module.FaithfullyFlat.lTensor_injective_iff_injective k U f,
    Module.FaithfullyFlat.lTensor_surjective_iff_surjective k U f⟩
