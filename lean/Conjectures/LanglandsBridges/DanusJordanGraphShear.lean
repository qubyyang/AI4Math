import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Prod

theorem Conjectures.LanglandsBridges.DanusJordanGraphShear : (by
  classical
  exact
    ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B]
      [Module k B] (T : Module.End k A) (S : Module.End k B)
      (π : A →ₗ[k] B) (l : Module.Dual k B),
      (∀ a, S (π a) = π (T a)) →
      ∃ e : (A × B) ≃ₗ[k] (A × B),
        (∀ x, e x = (x.1, x.2 + π x.1)) ∧
        (∀ x, e (T x.1,S x.2) = (T (e x).1,S (e x).2)) ∧
        Submodule.map e.toLinearMap (Submodule.prod ⊤ (LinearMap.ker l)) =
          LinearMap.ker ((l.comp (LinearMap.snd k A B)) -
            (l.comp π).comp (LinearMap.fst k A B))) := by
  intro k A B _ _ _ _ _ T S π l hIntertwine
  let e : (A × B) ≃ₗ[k] (A × B) :=
    { toLinearMap := (LinearMap.fst k A B).prod
        (LinearMap.snd k A B + π.comp (LinearMap.fst k A B))
      invFun := fun x => (x.1, x.2 - π x.1)
      left_inv := by
        intro x
        change (x.1, (x.2 + π x.1) - π x.1) = x
        exact Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := by
        intro x
        change (x.1, (x.2 - π x.1) + π x.1) = x
        exact Prod.ext rfl (sub_add_cancel _ _) }
  refine ⟨e, fun x => rfl, ?_, ?_⟩
  · intro x
    change (T x.1, S x.2 + π (T x.1)) = (T x.1, S (x.2 + π x.1))
    rw [S.map_add, hIntertwine x.1]
  · apply Submodule.ext
    intro x
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy0 : l y.2 = 0 := LinearMap.mem_ker.mp (Submodule.mem_prod.mp hy).2
      change l (y.2 + π y.1) - l (π y.1) = 0
      rw [l.map_add, add_sub_cancel_right, hy0]
    · intro hx
      refine ⟨e.symm x, Submodule.mem_prod.mpr ⟨Submodule.mem_top, ?_⟩,
        e.apply_symm_apply x⟩
      apply LinearMap.mem_ker.mpr
      change l (x.2 - π x.1) = 0
      exact (l.map_sub _ _).trans hx
