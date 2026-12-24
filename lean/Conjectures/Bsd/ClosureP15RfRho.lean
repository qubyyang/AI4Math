import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15RfRho : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) (Y : W.C.RF), (F.table Y).ρ = Y.ρ * z) := by
  intro W V _ _ F z H Y
  exact H.r (Y.obj (.tape 1))
