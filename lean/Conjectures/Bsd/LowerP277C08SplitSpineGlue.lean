import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.LowerP277C08SplitSpineGlue : (Conjectures.Bsd.LowerSweetSpotV1.GlueSplitSpine) := by
  intro upTheory splitTheory
  exact ⟨Conjectures.Bsd.LowerSweetSpotV1.SplitTheoryAndNSat.ultralimit_splitting⟩
