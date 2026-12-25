import Conjectures.Bsd.ClosureExportErUpperMegaA

open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Ballet

theorem Conjectures.Bsd.ClosureErBalletPerformanceOfRun : (Conjectures.Bsd.ErUpperMegaA.Targets.BalletPerformanceOfRun) := by
  change RunTheorem → Ballet.Theorem
  intro run m hm K hK
  refine ⟨K, hK, ?_⟩
  intro G κC κH C V V' d q ε p z a floor packs angle quota
  exfalso
  -- On the false copy the original spins retain all their estimates.
  -- A flag in the true copy measures only the target's Boolean coordinate.
  let W : HX.SpaceObj G κC := {
    Carrier := V.Carrier
    dim := max 0 (G.res G.v⁻¹)
    dim_nonneg := le_max_left _ _
    volumeUnit := V.volumeUnit
    mass := V.mass
    Sub := V.Sub
    Flag := V.Flag × Bool
    Aut := Bool
    cut := fun f => V.cut f.1
    subDim := V.subDim
    subLe := V.subLe
    subInf := V.subInf
    subTop := V.subTop
    subBot := V.subBot
    subDelta := V.subDelta
    subLeak := V.subLeak
    box := fun f => V.box f.1
    nd := fun f g => if f.2 then (if g.2 then 1 else 0) else V.nd f.1 g.1
    npair := fun f g => V.npair f.1 g.1
    ntail := fun f g => V.ntail f.1 g.1
    ntr := fun f => V.ntr f.1
    nudged := fun f g => V.nudged f.1 g.1
    fits := fun f => V.fits f.1
    scaleFlag := fun c f => (V.scaleFlag c f.1, false)
    addFlag := fun f g => (V.addFlag f.1 g.1, false)
    segFlag := fun f g t => (V.segFlag f.1 g.1 t, false)
    moveAut := fun b f => (f.1, b && f.2)
    zeroFlag := (V.zeroFlag, false)
    unitPt := fun f => V.unitPt f.1
  }
  let liftSpin : Spin V → Spin W := fun s =>
    ⟨(s.base, false), fun u => (s.run u, false)⟩
  let b : Play d q ε W := {
    P := (p.P, false)
    y := liftSpin p.y
    x := liftSpin p.x
    M := fun j => decide (j ≠ 0)
    vote := fun j => (p.vote j, true)
  }
  have bp : b.Packs z := {
    box := packs.box
    y_zero := congrArg (fun f : V.Flag => (f, false)) packs.y_zero
    x_zero := congrArg (fun f : V.Flag => (f, false)) packs.x_zero
    y_trace := packs.y_trace
    x_trace := packs.x_trace
    y_neutral := packs.y_neutral
    x_neutral := packs.x_neutral
    z_pos := packs.z_pos
  }
  have ba : b.Angle K := ⟨angle.line, angle.tail, angle.lipschitz, angle.switch⟩
  have wide : (G.res G.v⁻¹).val ≤ W.dim.val :=
    show G.res G.v⁻¹ ≤ max 0 (G.res G.v⁻¹) from le_max_right _ _
  have fit : Fit b z K := ⟨floor.small, floor.large, wide, bp, ba, hK⟩
  obtain ⟨S, hs⟩ := run b fit
  let r : d.RunIdx := ⟨0, d.pos⟩
  obtain ⟨R, hg, _⟩ := quota.gate 1 Nat.zero_lt_one d.pos
  have gate : b.Gate (r.val + 1) (R, false) :=
    ⟨hg.box, hg.nonneg_npair, hg.size_bound⟩
  let probe : W.Flag := (V.zeroFlag, true)
  let X := HX.prodFlag (V := W) probe probe
  -- The singleton reach set contains the initial point up to zero span.
  -- The vote changes the first target coordinate, forcing final span one.
  obtain ⟨Y, hY, hspan⟩ := hs.approach r (R, false) gate
    (fun _ Y => Y = X)
    ⟨X, rfl, by
      change (0 : HReal) + 0 ≤ 0
      exact le_of_eq (add_zero _)⟩
    (fun _ _ _ _ h => h) (1 / 2) (by norm_num)
  change Y = X at hY
  rw [hY] at hspan
  change (1 : HReal) + 0 ≤ Scale.stdRingHom (1 / 2) at hspan
  rw [map_div₀, map_one, map_ofNat] at hspan
  norm_num at hspan
