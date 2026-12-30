import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

theorem Conjectures.LanglandsBridges.DanusPrimarySandwich : (by
  classical
  exact
    ∀ (k U V : Type) [Field k] [CharZero k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] (i : U →ₗ[k] V) (r : V →ₗ[k] U)
      (A : Module.End k U) (B : Module.End k V) (p : Polynomial k),
      (∀ u, r (i u) = u) → (∀ u, B (i u) = i (A u)) →
      (∀ v, A (r v) = r (B v)) →
      (∀ v ∈ LinearMap.ker r, B ((B - 60) v) = 0) →
      p.eval 0 = 0 → p.eval 60 = 0 →
      Polynomial.aeval B p = i.comp ((Polynomial.aeval A p).comp r)) := by
  classical
  intro k U V _ _ _ _ _ _ i r A B p hri hBi _ hquad hp0 hp60
  have hpow (n : ℕ) (u : U) : (B ^ n) (i u) = i ((A ^ n) u) := by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp, ih, hBi]
  have hLift (q : Polynomial k) (u : U) :
      Polynomial.aeval B q (i u) = i (Polynomial.aeval A q u) := by
    refine Polynomial.induction_on'
      (motive := fun q => Polynomial.aeval B q (i u) = i (Polynomial.aeval A q u))
      q ?_ ?_
    · intro q₁ q₂ h₁ h₂
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
    · intro n a
      simp only [Polynomial.aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply,
        hpow, LinearMap.map_smul]
  have hX : (Polynomial.X : Polynomial k) ∣ p := by
    simpa only [Polynomial.C_0, sub_zero] using
      (Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot (0 : k) from hp0))
  obtain ⟨q, hp⟩ := hX
  have hq60 : q.eval 60 = 0 := by
    rw [hp, Polynomial.eval_mul, Polynomial.eval_X] at hp60
    exact (mul_eq_zero.mp hp60).resolve_left
      (Nat.cast_ne_zero.mpr (by decide : (60 : ℕ) ≠ 0))
  obtain ⟨s, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot (60 : k) from hq60)
  have hpFactor : p = s * (Polynomial.X * (Polynomial.X - Polynomial.C (60 : k))) := by
    calc
      p = Polynomial.X * ((Polynomial.X - Polynomial.C (60 : k)) * s) := by rw [hp, hq]
      _ = s * (Polynomial.X * (Polynomial.X - Polynomial.C (60 : k))) :=
        (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  have hKill (w : V) (hw : w ∈ LinearMap.ker r) : Polynomial.aeval B p w = 0 := by
    simp only [hpFactor, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_ofNat,
      mul_apply_eq_comp, hquad w hw, map_zero]
  apply LinearMap.ext
  intro v
  change Polynomial.aeval B p v = i (Polynomial.aeval A p (r v))
  let w := v - i (r v)
  have hw : w ∈ LinearMap.ker r := by
    simp only [LinearMap.mem_ker, w, map_sub, hri, sub_self]
  calc
    Polynomial.aeval B p v = Polynomial.aeval B p (w + i (r v)) := by
      rw [show w + i (r v) = v from sub_add_cancel v (i (r v))]
    _ = i (Polynomial.aeval A p (r v)) := by
      rw [map_add, hKill w hw, zero_add, hLift]
