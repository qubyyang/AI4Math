import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

open Conjectures.Bsd
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.RadcomC06Faithful Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerSweetSpotV1

theorem Conjectures.Bsd.LowerP277C07StageGlue : (Conjectures.Bsd.LowerSweetSpotV1.GlueC07Stage) := by
  unfold GlueC07Stage
  intro _ _ _ _ _ _ _
  have axes : PhaseV.Axes {4} := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro i hi
    rw [Finset.mem_singleton.mp hi]
  -- valid_right only compares packets, so it also applies with empty pen support.
  have noValid {T : SeedEcTower.Tower} [T.Laws] {W : Coh} [Coords W]
      {P : GoodSet} [RRegular W P] {K : ℝ} (v : VMark T .E W P)
      (hv : v.Valid {4} 1 K) : False := by
    let v' : VMark T .E W P := { v with V := { v.V with supp := ∅ } }
    have hzero : W.Neutral 0 := Wide.zero
    have hv' := C07OperationTheory.valid_right (v' := v') hv 0 hzero (fun _ _ => rfl)
    have he : (∅ : Finset ℕ) = {4} := hv'.toActions.pd_supp
    exact Finset.notMem_empty 4 (he.symm ▸ Finset.mem_singleton_self 4)
  constructor
  · intro T _ _ _ W _ _ _ _ _ _ P _ Y K h
    obtain ⟨v, hv⟩ := C07RawThm.raw h axes
    exact (noValid v.toVMark hv.toPhaseVPrepared.toVMarkStrong.toValid).elim
  · intro T _ _ _ P W _ _ _ _ V _ _ _ _ G Y R K h
    obtain ⟨v, hv⟩ := h.primed axes
    exact (noValid v.toVMark hv.toValid).elim
