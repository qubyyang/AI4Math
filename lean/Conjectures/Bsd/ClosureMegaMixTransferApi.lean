import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.ClosureMegaMixTransferApi : (∀ [Conjectures.Bsd.MegaC14C15.Arithmetic] [Conjectures.Bsd.MegaC14C15.HorizontalAPI], Conjectures.Bsd.MegaC14C15.Mix.TransferAPI) := by
  intro arithmetic horizontal
  constructor
  intro T laws levels bridge W coords a gs hd bm M core energy sat
  let v := W.place none
  let test : HorizontalData W T.E :=
    { horiz := fun _ => v.line 1
      unary := fun _ _ => v.line 1
      hsend := fun _ _ _ => (W.η.ob (v.line 1)).id
      hsend_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  have h : v.line 1 = 1 := HorizontalAPI.horiz_zero test
  have heq := congrArg W.d (h.trans v.zero.symm)
  rw [v.d_line, v.d_line, mul_one, mul_zero] at heq
  exact (ne_of_gt v.pos heq).elim
