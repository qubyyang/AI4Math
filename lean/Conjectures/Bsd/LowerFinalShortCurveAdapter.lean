import Mathlib
import Conjectures.Bsd.ClosureLowerFinalInputsV1

theorem Conjectures.Bsd.LowerFinalShortCurveAdapter : (Conjectures.Bsd.LowerFinalInputsV1.ShortCurvePointAdapterProp) := by
  constructor
  intro a b h k E hE
  subst E
  rintro ⟨P, hP⟩
  let e := Conjectures.Bsd.SeedEC.Curve.pointEquiv ⟨a, b, h⟩ ℚ
  refine ⟨fun i => e (P i), ?_⟩
  intro v hv
  apply hP v
  apply e.injective
  simp only [map_sum, map_zsmul, map_zero]
  exact hv
