import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Basis.Prod

theorem Conjectures.LanglandsBridges.DanusSiteCochainBasisLifts : (by
  classical
  exact
    ∀ (k U V W I J : Type) [Field k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (a : U →ₗ[k] V) (p : V →ₗ[k] W) (b : Module.Basis I k U)
      (c : Module.Basis J k W) (s : J → V),
      Function.Injective a → LinearMap.range a = LinearMap.ker p →
      (∀ j, p (s j) = c j) →
      ∃ d : Module.Basis (I ⊕ J) k V, (∀ i, d (.inl i) = a (b i)) ∧
        (∀ j, d (.inr j) = s j) ∧
        (∀ x j, d.repr x (.inr j) = c.repr (p x) j)) := by
  classical
  intro k U V W I J _ _ _ _ _ _ _ a p b c s ha hex hs
  let lift : W →ₗ[k] V := c.constr k s
  have lift_basis (j : J) : lift (c j) = s j :=
    c.constr_basis k s j
  have project_lift (w : W) : p (lift w) = w := by
    have h : p.comp lift = (LinearMap.id : W →ₗ[k] W) := by
      apply c.ext
      intro j
      change p (lift (c j)) = c j
      rw [lift_basis, hs]
    exact congrArg (fun g : W →ₗ[k] W => g w) h
  have project_left (u : U) : p (a u) = 0 := by
    have hu := LinearMap.mem_range_self a u
    rw [hex] at hu
    exact LinearMap.mem_ker.mp hu
  let f : (U × W) →ₗ[k] V := a.coprod lift
  have project (y : U × W) : p (f y) = y.2 := by
    change p (a y.1 + lift y.2) = y.2
    rw [map_add, project_left, project_lift, zero_add]
  have f_injective : Function.Injective f := by
    intro y z hyz
    have hsnd : y.2 = z.2 :=
      (project y).symm.trans ((congrArg p hyz).trans (project z))
    apply Prod.ext
    · apply ha
      change a y.1 + lift y.2 = a z.1 + lift z.2 at hyz
      rw [hsnd] at hyz
      exact add_right_cancel hyz
    · exact hsnd
  have f_surjective : Function.Surjective f := by
    intro x
    have hx : x - lift (p x) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub, project_lift, sub_self]
    rw [← hex] at hx
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hx
    refine ⟨(u, p x), ?_⟩
    change a u + lift (p x) = x
    rw [hu, sub_add_cancel]
  let e : (U × W) ≃ₗ[k] V :=
    LinearEquiv.ofBijective f ⟨f_injective, f_surjective⟩
  refine ⟨(b.prod c).map e, ?_, ?_, ?_⟩
  · intro i
    rw [Module.Basis.map_apply]
    change (a.coprod lift) ((b.prod c) (Sum.inl i)) = a (b i)
    rw [LinearMap.coprod_apply, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, map_zero, add_zero]
  · intro j
    rw [Module.Basis.map_apply]
    change (a.coprod lift) ((b.prod c) (Sum.inr j)) = s j
    rw [LinearMap.coprod_apply, Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd, map_zero, zero_add, lift_basis]
  · intro x j
    change (b.prod c).repr (e.symm x) (.inr j) = c.repr (p x) j
    have hx := project (e.symm x)
    change p (e (e.symm x)) = (e.symm x).2 at hx
    rw [e.apply_symm_apply] at hx
    rw [Module.Basis.prod_repr_inr, ← hx]
