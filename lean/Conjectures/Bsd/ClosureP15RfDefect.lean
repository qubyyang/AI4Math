import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

theorem Conjectures.Bsd.ClosureP15RfDefect : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here] {F : W.C.Map V.C} {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z) {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.BaseRF P) (B : Conjectures.Bsd.SeedC04.Box) (w : ℝ), (F.table Y).defect B w = Y.defect B w * z) := by
  intro W V _ _ F z H P Y h B w
  exact H.defect h B w
