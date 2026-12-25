import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

open Conjectures.Bsd.MegaC14C15

theorem Conjectures.Bsd.ClosureMegaMixComparisonThm : (∀ [Conjectures.Bsd.MegaC14C15.Sheet.BackAPI] [Conjectures.Bsd.MegaC14C15.Coh.Affordable.API] [Conjectures.Bsd.MegaC14C15.HorizontalAPI] [Conjectures.Bsd.MegaC14C15.Arithmetic], Conjectures.Bsd.MegaC14C15.Mix.ComparisonThm) := by
  intro _ _ _ _
  constructor
  intro T _ _ _ W coords
  let v := W.place none
  let hd : HorizontalData W T.E :=
    { horiz := fun _ => v.line 1
      unary := fun _ _ => v.line 1
      hsend := fun _ _ _ => (W.η.ob (v.line 1)).id
      hsend_on := fun _ _ _ => ⟨rfl, rfl⟩ }
  have h : v.line 1 = 1 := HorizontalAPI.horiz_zero hd
  have he := congrArg W.d (h.trans v.zero.symm)
  rw [v.d_line, v.d_line, mul_one, mul_zero] at he
  exact (v.pos.ne' he).elim
