import Mathlib

theorem Conjectures.LanglandsBridges.E8HyperplaneSquareAndSupportedLift : (by
  classical
  exact
    ∀ (E A : Type) [Field E] [CharZero E] [Ring A] [Algebra E A]
      (R G h : A),
      h = (14 : E) • (G * R) → R * G = 0 →
      h ^ 2 = 0 ∧
      ∀ (D W X Y Z : Type) [AddCommGroup D] [Module E D]
        [AddCommGroup W] [Module E W] [AddCommGroup X] [Module E X]
        [AddCommGroup Y] [Module E Y] [AddCommGroup Z] [Module E Z]
        (g : D →ₗ[E] X) (s : W →ₗ[E] X) (r : X →ₗ[E] Z)
        (t : X →ₗ[E] Y) (q : W →ₗ[E] Y)
        (D' : Type) [AddCommGroup D'] [Module E D'] (u : Y →ₗ[E] D'),
        Function.Bijective g → Function.Bijective u →
        LinearMap.range s = LinearMap.ker r → r.comp g = 0 →
        t.comp s = q → u.comp (t.comp g) = 0 →
        (∃ f : D →ₗ[E] W, s.comp f = g) ∧
        ∀ f : D →ₗ[E] W, s.comp f = g →
          Function.Injective f ∧ q.comp f = 0 ∧
          ∃ p : W →ₗ[E] D, p.comp f = LinearMap.id) := by
  classical
  intro E A _ _ _ _ R G h hh hRG
  constructor
  · rw [hh, pow_two, smul_mul_assoc, mul_smul_comm, mul_assoc G R,
      ← mul_assoc R G R, hRG, zero_mul, mul_zero, smul_zero, smul_zero]
  intro D W X Y Z _ _ _ _ _ _ _ _ _ _ g s r t q D' _ _ u hg hu hs hrg hts hutg
  constructor
  · apply Module.projective_lifting_property s g
    intro x
    obtain ⟨d, rfl⟩ := hg.2 x
    change g d ∈ LinearMap.range s
    rw [hs, LinearMap.mem_ker]
    exact DFunLike.congr_fun hrg d
  intro f hf
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply hg.1
    rw [← hf, LinearMap.comp_apply, LinearMap.comp_apply, hab]
  · rw [← hts, LinearMap.comp_assoc, hf]
    ext d
    apply hu.1
    rw [LinearMap.zero_apply, map_zero]
    exact DFunLike.congr_fun hutg d
  · let e := LinearEquiv.ofBijective g hg
    refine ⟨e.symm.toLinearMap.comp s, ?_⟩
    rw [LinearMap.comp_assoc, hf]
    ext d
    exact e.symm_apply_apply d
