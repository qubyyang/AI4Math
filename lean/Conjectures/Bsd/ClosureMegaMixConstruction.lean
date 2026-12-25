import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.ClosureMegaMixConstruction : (∀ [Conjectures.Bsd.MegaC14C15.HorizontalAPI] [Conjectures.Bsd.RadcomC14C15A.PenSteps], Conjectures.Bsd.MegaC14C15.Mix.Construction) := by
  intro _ _
  constructor
  intro T _ _ _ W _ a gs hd bm A hA
  let v := W.place none
  let data : HorizontalData W T.E :=
    { horiz := fun _ => v.line 1
      unary := hd.unary
      hsend := fun _ _ _ => (W.η.ob (v.line 1)).id
      hsend_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  have h : v.line 1 = 1 := HorizontalAPI.horiz_zero data
  have hdg := congrArg W.d (h.trans v.zero.symm)
  rw [v.d_line, v.d_line, mul_one, mul_zero] at hdg
  exact (v.pos.ne' hdg).elim
