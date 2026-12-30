import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

theorem Conjectures.LanglandsBridges.DanusReverseFlagSplitting : (by
  classical
  exact
    ∀ (k : Type) [Field k] (I : Type) (r : I)
      (H V W : Type) [AddCommGroup H] [AddCommGroup V] [AddCommGroup W]
      [Module k H] [Module k V] [Module k W]
      [FiniteDimensional k V] [FiniteDimensional k W]
      (p : I → H →ₗ[k] V) (u : I → V ≃ₗ[k] V)
      (q : V →ₗ[k] W) (s : W →ₗ[k] H),
      Module.finrank k V = Module.finrank k W →
      (∀ i x, u i (p i x) = p r x) →
      (∀ w, q (p r (s w)) = w) →
      ∃ e : V ≃ₗ[k] W, e.toLinearMap = q ∧
        ∀ i, (∀ v, p i (s (e (u i v))) = v) ∧
          LinearMap.ker (p i) = LinearMap.ker (p r) ∧
          IsCompl (LinearMap.ker (p i)) (LinearMap.range s)) := by
  classical
  intro k _ I r H V W _ _ _ _ _ _ _ _ p u q s hdim hcompat hsection
  have hsurj : Function.Surjective q := fun w => ⟨p r (s w), hsection w⟩
  have hinj : Function.Injective q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q) hdim).mpr hsurj
  let e : V ≃ₗ[k] W := LinearEquiv.ofBijective q ⟨hinj, hsurj⟩
  have he (v : V) : e v = q v := rfl
  refine ⟨e, LinearMap.ext he, ?_⟩
  intro i
  have hright (v : V) : p i (s (e (u i v))) = v := by
    apply (u i).injective
    rw [hcompat i, he]
    exact hinj (hsection (q (u i v)))
  have hker : LinearMap.ker (p i) = LinearMap.ker (p r) := by
    apply Submodule.ext
    intro x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      rw [← hcompat i x, hx, map_zero]
    · intro hx
      apply (u i).injective
      rw [hcompat i, hx, map_zero]
  refine ⟨hright, hker, ⟨?_, ?_⟩⟩
  · rw [hker, Submodule.disjoint_def]
    intro x hx hs
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hs
    have hw : w = 0 := by
      rw [← hsection w, LinearMap.mem_ker.mp hx, map_zero]
    rw [hw, map_zero]
  · rw [codisjoint_iff_le_sup]
    intro x _
    let w := e (u i (p i x))
    have hw : p i (s w) = p i x := hright (p i x)
    refine Submodule.mem_sup.mpr
      ⟨x - s w, ?_, s w, LinearMap.mem_range_self s w, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, hw, sub_self]
