import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Order

theorem Conjectures.LanglandsBridges.GoldmanVerticalRank : (by
  classical
  exact
    ∀ (K V U : Type*) [Field K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] [AddCommGroup U] [Module K U]
      [FiniteDimensional K U] (x : V →ₗ[K] U)
      (a : V →ₗ[K] (U →ₗ[K] K)) (ω : V →ₗ[K] (V →ₗ[K] K)),
      Function.Surjective x →
      (∀ v w : V, ω v w = a v (x w) - a w (x v)) →
      2 * Module.finrank K (Submodule.map a (LinearMap.ker x)) ≤
        Module.finrank K (LinearMap.range ω)) := by
  classical
  intro K V U _ _ _ _ _ _ _ x a ω hx hω
  let S := Submodule.map a x.ker
  let f := x.comp ω.ker.subtype
  let g := a.comp x.ker.subtype
  have hzero (v : ω.ker) (w : V) : ω (v : V) w = 0 := by
    rw [LinearMap.mem_ker.mp v.property, LinearMap.zero_apply]
  have hrange : f.range ≤ S.dualCoannihilator := by
    intro u hu
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hu
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro φ hφ
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hφ
    have hw0 : x w = 0 := LinearMap.mem_ker.mp hw
    have h := hzero v w
    rw [hω] at h
    change a w (x (v : V)) = 0
    simpa only [hw0, map_zero, zero_sub, neg_eq_zero] using h
  let j : f.ker →ₗ[K] x.ker :=
    LinearMap.codRestrict x.ker (ω.ker.subtype.comp f.ker.subtype) (by
      intro v
      exact v.property)
  let i : f.ker →ₗ[K] g.ker :=
    LinearMap.codRestrict g.ker j (by
      intro v
      have hv : x ((v : ω.ker) : V) = 0 := LinearMap.mem_ker.mp v.property
      apply LinearMap.mem_ker.mpr
      change a ((v : ω.ker) : V) = 0
      ext u
      obtain ⟨w, rfl⟩ := hx u
      have h := hzero (v : ω.ker) w
      rw [hω] at h
      simpa only [hv, map_zero, sub_zero, LinearMap.zero_apply] using h)
  have hi : Function.Injective i := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : g.ker => ((z : x.ker) : V)) h
  have hkerDim := LinearMap.finrank_le_finrank_of_injective hi
  have hrangeDim := Submodule.finrank_mono hrange
  have hgRange : g.range = S := by
    change (a.comp x.ker.subtype).range = x.ker.map a
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hg := g.finrank_range_add_finrank_ker
  rw [hgRange] at hg
  have hxDim := x.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective x hx, finrank_top] at hxDim
  have hf := f.finrank_range_add_finrank_ker
  have hωDim := ω.finrank_range_add_finrank_ker
  have hS := Subspace.finrank_add_finrank_dualCoannihilator_eq S
  have dimension_bound (imageSize annihilatorSize targetSize sourceSize
      verticalSize restrictedKernelSize radicalImageSize radicalKernelSize
      radicalSize formRank : ℕ)
      (hk : radicalKernelSize ≤ restrictedKernelSize)
      (hr : radicalImageSize ≤ annihilatorSize)
      (ha : imageSize + restrictedKernelSize = verticalSize)
      (hp : targetSize + verticalSize = sourceSize)
      (hf' : radicalImageSize + radicalKernelSize = radicalSize)
      (hform : formRank + radicalSize = sourceSize)
      (hd : imageSize + annihilatorSize = targetSize) :
      2 * imageSize ≤ formRank := by
    omega
  exact dimension_bound (Module.finrank K S)
    (Module.finrank K S.dualCoannihilator) (Module.finrank K U) (Module.finrank K V)
    (Module.finrank K x.ker) (Module.finrank K g.ker) (Module.finrank K f.range)
    (Module.finrank K f.ker) (Module.finrank K ω.ker) (Module.finrank K ω.range)
    hkerDim hrangeDim hg hxDim hf hωDim hS
