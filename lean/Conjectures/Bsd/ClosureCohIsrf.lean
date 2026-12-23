import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact

theorem Conjectures.Bsd.ClosureCohIsrf : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here] {P : Conjectures.Bsd.SeedC04.GoodSet} [W.RRegular P] (X : (W.R P).Ob), (W.rf X).IsRF P) := by
  intro W _ P _ X
  exact Conjectures.Bsd.SeedC03.Coh.isRF (W := W) (P := P) X
