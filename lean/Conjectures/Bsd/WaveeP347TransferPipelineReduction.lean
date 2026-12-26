import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext6
import Conjectures.Bsd.ClosureExportRadcomC06StageSig
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureLowerWaveEV1

theorem Conjectures.Bsd.WaveeP347TransferPipelineReduction : ((Conjectures.Bsd.LowerWaveEV1.TransferLiftService → Conjectures.Bsd.LowerWaveEV1.TransferPipelineTheory) ∧ (∀ {s : ℕ → Finset ℕ} {B' : ℕ → Conjectures.Bsd.SeedC03.HMat ℕ} {N : Conjectures.Bsd.SeedC03.Sheet} [N.Length] {Y : ℕ → N.Ob}, Conjectures.Bsd.LowerWaveEV1.TransferStepData s B' N Y → ∀ n k : ℕ, s n ⊆ s (n + k))) := by
  constructor
  · intro service
    refine ⟨service, ⟨?_⟩⟩
    intro T laws W coords scaled tor dense trimmed monster P regular linear wide len
      E K s B Y good steps supply
    choose q m h using supply
    exact ⟨q, m, h⟩
  · intro s B' N len Y steps n k
    induction k with
    | zero => exact fun _ hi => hi
    | succ k ih =>
      exact fun _ hi => steps.mono (n + k) (ih hi)
