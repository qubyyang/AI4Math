import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

theorem Conjectures.LanglandsBridges.DanusTopCoefficientLiftIndependence : (by
  classical
  exact
    ∀ (k U V W X I : Type) [Field k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [AddCommGroup X] [Module k X] (p : U →ₗ[k] V) (e : U →ₗ[k] W)
      (d : W →ₗ[k] X) (j : V →ₗ[k] X) (u : I → U),
      d.comp e = j.comp p → Function.Injective j → LinearIndependent k (p ∘ u) →
      LinearIndependent k ((d.ker.mkQ) ∘ e ∘ u) ∧
        Disjoint (Submodule.span k (Set.range (e ∘ u))) d.ker ∧ LinearIndependent k (e ∘ u)) := by
  classical
  intro k U V W X I _ _ _ _ _ _ _ _ _ p e d j u hcomp hj hp
  have hfamily : d ∘ (e ∘ u) = j ∘ (p ∘ u) := by
    funext i
    exact LinearMap.congr_fun hcomp (u i)
  have hdet : LinearIndependent k (d ∘ (e ∘ u)) := by
    rw [hfamily]
    exact hp.map' j (LinearMap.ker_eq_bot_of_injective hj)
  let q := d.ker.liftQ d le_rfl
  have hfactor : q ∘ (d.ker.mkQ ∘ e ∘ u) = d ∘ (e ∘ u) := by
    funext i
    exact LinearMap.congr_fun (Submodule.liftQ_mkQ d.ker d le_rfl) (e (u i))
  have hquot : LinearIndependent k (d.ker.mkQ ∘ e ∘ u) := by
    refine LinearIndependent.of_comp q ?_
    rwa [hfactor]
  refine ⟨hquot, ?_, LinearIndependent.of_comp d hdet⟩
  apply LinearMap.disjoint_ker.mpr
  intro x hx hdx
  rw [← Finsupp.range_linearCombination, LinearMap.mem_range] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [Finsupp.apply_linearCombination] at hdx
  have hc : c = 0 := linearIndependent_iff.mp hdet c hdx
  rw [hc, map_zero]
