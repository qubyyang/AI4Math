import Mathlib
import Conjectures.Bsd.ClosureLowerAccelV1

theorem Conjectures.Bsd.LowerP277C07OperationTheoryV2 : (Conjectures.Bsd.LowerAccelV1.Repaired.C07OperationTheoryFixed) := by
  constructor
  · intros
    rename_i hpin
    exact ⟨hpin.actions, hpin.full⟩
  · intros
    assumption
  · intros
    rename_i hpin
    exact ⟨hpin.actions, hpin.full⟩
  · intros
    assumption
  · intros
    assumption
  · intros
    assumption
