import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.TangentConjugation

open ResearchSupport.Defs.Ramanujan.Integration

theorem Conjectures.GeneralizedRamanujan.CentralWeilIntertwiner : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B)
    (z : W → B.G) (a : B.G),
    (∀ w, ∀ g ∈ B.J, Commute (z w).val g) →
    (∀ w, a * P.r w * a⁻¹ = z w * Q.r w) →
    let T := fun (R : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B) (X : Module.End ℂ V) =>
      ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X ∧ ∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (R.r w).val X = (D.half w : ℂ)^2 • X
    (∀ w X, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X → ResearchSupport.Defs.Ramanujan.Integration.conjMap (z w).val X = X) ∧
    (∀ X, T P X ↔ T Q (ResearchSupport.Defs.Ramanujan.Integration.conjMap a.val X)) ∧
    (∀ g ∈ B.J, (∀ w, Commute g (P.r w).val) ↔
      ∀ w, Commute (a.val * g * a.val⁻¹) (Q.r w).val)) := by
  classical
  intro W V _ _ _ _ _ D B P Q z a hz ha
  dsimp only
  have fixZ (w : W) (X : Module.End ℂ V) (h : Tangent B.J X) :
      conjMap (z w).val X = X := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro f
    let l := f.comp (conjMap (z w).val - LinearMap.id)
    have hv : Vanishes B.J (MvPolynomial.X l) := by
      intro g hg
      have e : (z w).val * g * (z w).val⁻¹ = g := by
        rw [(hz w g hg).eq, mul_inv_cancel_right]
      have eg : conjMap (z w).val g.val = g.val := congrArg Units.val e
      simp [test, l, eg]
    have hd := h _ hv
    simp only [test, MvPolynomial.eval_X, map_add, map_smul, smul_eq_mul] at hd
    have d : HasDerivAt (fun t : ℂ => l 1 + t * l X) (l X) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const (l X)).const_add (l 1))
    exact d.unique hd
  have tr (u : B.G) (X : Module.End ℂ V) (h : Tangent B.J X) :
      Tangent B.J (conjMap u.val X) :=
    Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J u.val
      (B.normal _ u.property) X h
  have compose (u v : (Module.End ℂ V)ˣ) (X : Module.End ℂ V) :
      conjMap u (conjMap v X) = conjMap (u * v) X :=
    ResearchSupport.Defs.Ramanujan.Integration.conj_mul u v X
  have undo (u : (Module.End ℂ V)ˣ) (X : Module.End ℂ V) :
      conjMap u⁻¹ (conjMap u X) = X := by
    rw [compose, inv_mul_cancel, ResearchSupport.Defs.Ramanujan.Integration.conj_apply]
    simp
  have eqw (w : W) :
      a.val * (P.r w).val * a.val⁻¹ = (z w).val * (Q.r w).val :=
    congrArg Subtype.val (ha w)
  refine ⟨fixZ, ?_, ?_⟩
  · intro X
    have transport (h : Tangent B.J X) (w : W) :
        conjMap a.val (conjMap (P.r w).val X) =
          conjMap (Q.r w).val (conjMap a.val X) := by
      have e := eqw w
      rw [mul_inv_eq_iff_eq_mul] at e
      rw [compose, e, mul_assoc, ← compose, ← compose]
      exact fixZ w _ (tr (Q.r w) _ (tr a X h))
    constructor
    · rintro ⟨h, hcov⟩
      refine ⟨tr a X h, fun w => ?_⟩
      rw [← transport h w, hcov w, map_smul]
    · rintro ⟨h, hcov⟩
      have hx := tr a⁻¹ _ h
      change Tangent B.J (conjMap a.val⁻¹ (conjMap a.val X)) at hx
      rw [undo] at hx
      refine ⟨hx, fun w => ?_⟩
      have e := congrArg (conjMap a.val⁻¹) ((transport hx w).trans (hcov w))
      rwa [undo, map_smul, undo] at e
  · intro g hg
    apply forall_congr'
    intro w
    let c := MulAut.conj a.val
    have e : c (P.r w).val = (z w).val * (Q.r w).val := eqw w
    have hc : (z w).val * c g = c g * (z w).val :=
      (hz w _ (B.normal _ a.property g hg)).eq
    change g * (P.r w).val = (P.r w).val * g ↔
      c g * (Q.r w).val = (Q.r w).val * c g
    rw [← c.injective.eq_iff, map_mul, map_mul, e, ← mul_assoc, ← hc,
      mul_assoc, mul_assoc, mul_right_inj]
