import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact2

theorem Conjectures.Bsd.ClosureP15RestrictionTheory : (∀ [Conjectures.Bsd.SeedC04.RFTransport] [Conjectures.Bsd.SeedC03.Coh.RTheory] [Conjectures.Bsd.SeedC03.Coh.KDTheory], Conjectures.Bsd.SeedC04.RestrictionTheory) := by
  intro a b c
  exact @Conjectures.Bsd.SeedC04.restrictionTheory a b c
