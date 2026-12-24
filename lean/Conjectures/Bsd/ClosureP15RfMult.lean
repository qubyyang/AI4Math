import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15RfMult : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) (X : W.C.Radial), (F.table X).mult = X.mult * z) := by
  intro W V _ _ F z H X
  exact H.r (X.obj 1)
