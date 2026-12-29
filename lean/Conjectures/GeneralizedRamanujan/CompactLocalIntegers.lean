import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Adeles

open ResearchSupport.Defs.Ramanujan UniformSpace

theorem Conjectures.GeneralizedRamanujan.CompactLocalIntegers : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v : ResearchSupport.Defs.Ramanujan.Place F),
    IsCompact (ResearchSupport.Defs.Ramanujan.LocalIntegers v :
      Set (ResearchSupport.Defs.Ramanujan.LocalField v))) := by
  classical
  intro k F _ _ _ _ _ v
  letI : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  letI : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsDiscreteValuationRing v.val := v.property
  let w := asCurvePlace k v.val
  obtain ⟨t, htr, hfd, hsep⟩ := coordinateFromLocalParameter w
  haveI := AlgebraicCurve.isCurveOver_of_transcendental htr hfd hsep
  haveI : Module.Finite k w.ResidueField := AlgebraicCurve.IsCurveOver.finite_residueField w
  haveI : Finite (IsLocalRing.ResidueField v.val) :=
    (Module.finite_of_finite k : Finite w.ResidueField)
  let K := WithVal v.val.valuation
  let e : v.val ≃+* Valued.integer K :=
    { toFun := fun x => ⟨WithVal.toVal v.val.valuation x.val,
        (v.val.valuation_le_one_iff _).mpr x.property⟩
      invFun := fun x => ⟨x.val.ofVal, (v.val.valuation_le_one_iff _).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  haveI : IsDiscreteValuationRing (Valued.integer K) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  haveI : (Valued.v (R := K)).IsRankOneDiscrete := by
    constructor
    rw [WithVal.valueGroup_eq]
    exact Valuation.IsRankOneDiscrete.exists_generator_lt_one v.val.valuation
  letI : (Valued.v (R := K)).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) (by norm_num)
  have hb : TotallyBounded (Set.univ : Set (Valued.integer K)) :=
    (Valued.integer.totallyBounded_iff_finite_residueField (K := K)).mpr
      (Finite.of_equiv _ (IsLocalRing.ResidueField.mapEquiv e).toEquiv)
  have hs : TotallyBounded (Valued.integer K : Set K) := by
    have h := hb.image (show UniformContinuous (Subtype.val : Valued.integer K → K) from
      uniformContinuous_subtype_val)
    rw [Set.image_univ, Subtype.range_coe] at h
    exact h
  let f : K → LocalField v := fun x => ↑x
  have hp : f ⁻¹' (LocalIntegers v : Set (LocalField v)) = (Valued.integer K : Set K) := by
    ext x
    change Valued.v (↑x : Completion K) ≤ 1 ↔ Valued.v x ≤ 1
    rw [Valued.valuedCompletion_apply]
  have hd : DenseRange f := Completion.denseRange_coe
  have hsub := hd.subset_closure_image_preimage_of_isOpen
    (Valued.isOpen_valuationSubring (LocalField v))
  rw [hp] at hsub
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hs.image (show UniformContinuous f from Completion.uniformContinuous_coe K)).closure.subset hsub,
      (Valued.isClosed_valuationSubring (LocalField v)).isComplete⟩
