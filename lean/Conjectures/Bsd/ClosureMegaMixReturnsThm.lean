import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.ClosureMegaMixReturnsThm : (∀ [Conjectures.Bsd.MegaC14C15.Sheet.BackAPI] [Conjectures.Bsd.MegaC14C15.Coh.Affordable.API] [Conjectures.Bsd.MegaC14C15.HorizontalAPI] [Conjectures.Bsd.MegaC14C15.Mix.RestorationThm] [Conjectures.Bsd.MegaC14C15.Mix.TransferAPI] [Conjectures.Bsd.MegaC14C15.Arithmetic], Conjectures.Bsd.MegaC14C15.Mix.ReturnsThm) := by
  intro _ _ _ _ _ _
  constructor
  intro T _ _ _ W coords
  let v := W.place none
  let data : HorizontalData W T.E :=
    { horiz := fun _ => v.line 1
      unary := fun _ _ => v.line 1
      hsend := fun _ _ _ => (W.η.ob (v.line 1)).id
      hsend_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  have h : v.line 1 = 1 := HorizontalAPI.horiz_zero data
  have hw : v.weight = 0 := calc
    v.weight = W.d (v.line 1) := by rw [v.d_line, mul_one]
    _ = W.d (v.line 0) := congrArg W.d (h.trans v.zero.symm)
    _ = 0 := by rw [v.d_line, mul_zero]
  exact (v.pos.ne' hw).elim
