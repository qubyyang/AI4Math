import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact

theorem Conjectures.Bsd.ClosureCohRhoRf : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here] {P : Conjectures.Bsd.SeedC04.GoodSet} [W.RRegular P] (X : (W.R P).Ob), (W.rf X).ρ = X.rk) := by
  intro W _ P _ X
  exact Conjectures.Bsd.SeedC03.Coh.rho_rf (W := W) (P := P) X
