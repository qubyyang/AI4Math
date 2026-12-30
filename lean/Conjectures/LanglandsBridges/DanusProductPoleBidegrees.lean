import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator

theorem Conjectures.LanglandsBridges.DanusProductPoleBidegrees : (by
  classical
  exact
    ∀ (k V B : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup B] [Module k B] (p : Module.End k V) (q : Module.End k B)
      (L : Submodule k (TensorProduct k V B)),
      p*p = p → q*q = q →
      L ≤ LinearMap.ker (TensorProduct.map p (1-q)) →
      L ≤ LinearMap.ker (TensorProduct.map (1-p) q) →
      ∀ v b, v ≠ 0 → b ≠ 0 → TensorProduct.tmul k v b ∈ L →
        ((p v = v ∧ q b = b) ∨ (p v = 0 ∧ q b = 0))) := by
  classical
  intro k V B _ _ _ _ _ p q L _ _ hLeft hRight v b hv hb hL
  have tensor_zero {x : V} {y : B} (hxy : TensorProduct.tmul k x y = 0) :
      x = 0 ∨ y = 0 := by
    by_cases hx : x = 0
    · exact Or.inl hx
    · obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hx
      have hcontract := congrArg (fun t : TensorProduct k V B =>
        TensorProduct.lid k B (TensorProduct.map f (LinearMap.id : B →ₗ[k] B) t)) hxy
      right
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
        hf, one_smul, map_zero] using hcontract
  have h₁ : TensorProduct.tmul k (p v) (b - q b) = 0 := by
    simpa only [TensorProduct.map_tmul, LinearMap.sub_apply, Module.End.one_apply] using
      (LinearMap.mem_ker.mp (hLeft hL))
  have h₂ : TensorProduct.tmul k (v - p v) (q b) = 0 := by
    simpa only [TensorProduct.map_tmul, LinearMap.sub_apply, Module.End.one_apply] using
      (LinearMap.mem_ker.mp (hRight hL))
  by_cases hp : p v = 0
  · have hdiff : v - p v ≠ 0 := by
      simpa only [hp, sub_zero] using hv
    exact Or.inr ⟨hp, (tensor_zero h₂).resolve_left hdiff⟩
  · have hq : q b = b := (sub_eq_zero.mp ((tensor_zero h₁).resolve_left hp)).symm
    have hq_ne : q b ≠ 0 := by simpa only [hq] using hb
    have hp_fixed : p v = v := (sub_eq_zero.mp ((tensor_zero h₂).resolve_right hq_ne)).symm
    exact Or.inl ⟨hp_fixed, hq⟩
