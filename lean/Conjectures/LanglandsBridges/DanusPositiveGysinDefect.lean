import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

theorem Conjectures.LanglandsBridges.DanusPositiveGysinDefect : (by
  classical
  exact
    ∀ (k A L D J : Type) [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup L] [Module k L] [AddCommGroup D] [Module k D]
      [AddCommGroup J] [Module k J] [FiniteDimensional k A] [FiniteDimensional k D]
      (u : J →ₗ[k] A) (g : A →ₗ[k] L) (M : Submodule k L),
      Function.Injective u → LinearMap.range u = LinearMap.ker g →
      LinearMap.range g = M →
      Module.finrank k A = Module.finrank k M + Module.finrank k D →
      ∃ e : J ≃ₗ[k] D, ∃ s : M →ₗ[k] A, (∀ m, g (s m) = m.val) ∧
        ∃ F : (D × M) ≃ₗ[k] A, ∀ d m, F (d,m) = u (e.symm d) + s m) := by
  classical
  intro k A L D J _ _ _ _ _ _ _ _ _ _ _ u g M hu huk hr hdim
  have hM : Module.finrank k (LinearMap.range g) = Module.finrank k M :=
    congrArg (fun P : Submodule k L => Module.finrank k P) hr
  have hJ : Module.finrank k J = Module.finrank k (LinearMap.ker g) :=
    (LinearMap.finrank_range_of_inj (f := u) hu).symm.trans
      (congrArg (fun P : Submodule k A => Module.finrank k P) huk)
  have hdims : Module.finrank k J = Module.finrank k D :=
    Nat.add_left_cancel (calc
      Module.finrank k M + Module.finrank k J =
          Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.ker g) := by
        rw [hM, hJ]
      _ = Module.finrank k A := g.finrank_range_add_finrank_ker
      _ = Module.finrank k M + Module.finrank k D := hdim)
  let e : J ≃ₗ[k] D := by
    letI : FiniteDimensional k J := FiniteDimensional.of_injective u hu
    exact LinearEquiv.ofFinrankEq J D hdims
  let p : A →ₗ[k] M := LinearMap.codRestrict M g (fun a => by
    rw [← hr]
    exact LinearMap.mem_range_self g a)
  have hp : Function.Surjective p := by
    intro m
    have hm : m.val ∈ LinearMap.range g := by
      rw [hr]
      exact m.property
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hm
    exact ⟨a, Subtype.ext ha⟩
  obtain ⟨s, hps⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs (m : M) : g (s m) = m.val := by
    have hm : p (s m) = m := DFunLike.congr_fun hps m
    exact congrArg (fun x : M => x.val) hm
  have hu0 (j : J) : g (u j) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← huk]
    exact LinearMap.mem_range_self u j
  let f : D × M →ₗ[k] A := (u.comp e.symm.toLinearMap).coprod s
  have hf (d : D) (m : M) : f (d, m) = u (e.symm d) + s m := rfl
  have hproj (d : D) (m : M) : g (f (d, m)) = m.val := by
    rw [hf, map_add, hu0, hs, zero_add]
  have hinj : Function.Injective f := by
    rintro ⟨d₁, m₁⟩ ⟨d₂, m₂⟩ heq
    have hm : m₁ = m₂ := by
      apply Subtype.ext
      calc
        m₁.val = g (f (d₁, m₁)) := (hproj d₁ m₁).symm
        _ = g (f (d₂, m₂)) := congrArg (fun a : A => g a) heq
        _ = m₂.val := hproj d₂ m₂
    subst m₂
    rw [hf d₁ m₁, hf d₂ m₁] at heq
    exact Prod.ext (e.symm.injective (hu (add_right_cancel heq))) rfl
  have hsurj : Function.Surjective f := by
    intro a
    let m : M := p a
    have hker : a - s m ∈ LinearMap.ker g := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, hs]
      exact sub_self (g a)
    have hmem : a - s m ∈ LinearMap.range u := by
      rw [huk]
      exact hker
    obtain ⟨j, hj⟩ := LinearMap.mem_range.mp hmem
    refine ⟨(e j, m), ?_⟩
    rw [hf, e.symm_apply_apply, hj, sub_add_cancel]
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨e, s, hs, LinearEquiv.ofBijective f hbij, ?_⟩
  intro d m
  exact (LinearEquiv.ofBijective_apply f (hf := hbij) (d, m)).trans (hf d m)
