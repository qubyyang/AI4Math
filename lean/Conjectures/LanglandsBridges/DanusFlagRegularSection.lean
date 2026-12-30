import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.RepresentationTheory.Basic

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusFlagRegularSection : (by
  classical
  exact
    ∀ (k Z V : Type) [Field k] [Group Z] [Fintype Z] [AddCommGroup V] [Module k V]
      (ρ : Representation k Z V) (q : V →ₗ[k] (Z → k)),
      Function.Surjective q →
      (∀ (g : Z) (v : V) (z : Z), q (ρ g v) z = q v (g⁻¹ * z)) →
      ∃ (v : V) (s : (Z → k) →ₗ[k] V),
        (∀ f, s f = ∑ z : Z, f z • ρ z v) ∧
        (∀ f, q (s f) = f) ∧
        (∀ (g : Z) (f : Z → k), ρ g (s f) = s (fun z => f (g⁻¹ * z)))) := by
  classical
  intro k Z V _ _ _ _ _ ρ q hq hρ
  obtain ⟨v, hv⟩ := hq (fun z => if z = 1 then 1 else 0)
  have hdelta (z : Z) : q v z = (if z = 1 then 1 else 0) := congrFun hv z
  let s : (Z → k) →ₗ[k] V :=
    { toFun := fun f => ∑ z : Z, f z • ρ z v
      map_add' := by
        intro f f'
        change (∑ z : Z, (f z + f' z) • ρ z v) =
          (∑ z : Z, f z • ρ z v) + (∑ z : Z, f' z • ρ z v)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a f
        change (∑ z : Z, (a • f z) • ρ z v) = a • (∑ z : Z, f z • ρ z v)
        simp only [smul_eq_mul, mul_smul, Finset.smul_sum] }
  refine ⟨v, s, fun _ => rfl, ?_, ?_⟩
  · intro f
    funext x
    change q (∑ z : Z, f z • ρ z v) x = f x
    simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply,
      hρ, hdelta, inv_mul_eq_one]
    calc
      (∑ z : Z, f z • (if z = x then (1 : k) else 0)) =
          f x • (if x = x then (1 : k) else 0) := by
        refine Finset.sum_eq_single_of_mem x (Finset.mem_univ x) ?_
        intro z _ hz
        simp [hz]
      _ = f x := by simp [smul_eq_mul]
  · intro g f
    change ρ g (∑ z : Z, f z • ρ z v) = ∑ z : Z, f (g⁻¹ * z) • ρ z v
    simp only [map_sum, LinearMap.map_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
    intro z
    change f z • ρ g (ρ z v) = f (g⁻¹ * (g * z)) • ρ (g * z) v
    rw [inv_mul_cancel_left, map_mul, mul_apply_eq_comp]
