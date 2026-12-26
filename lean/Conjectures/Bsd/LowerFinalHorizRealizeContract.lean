import Mathlib
import Conjectures.Bsd.ClosureLowerFinalInputsV1

theorem Conjectures.Bsd.LowerFinalHorizRealizeContract : (Conjectures.Bsd.LowerFinalInputsV1.HorizRealizeContract) := by
  constructor
  · intro api W coords E
    obtain ⟨hr⟩ := @Conjectures.Bsd.LowerHorizEndFixV1.HorizontalAPIFixed.realize api W coords E
    refine ⟨hr, hr.horiz_zero, ?_, hr.neutral_horiz, hr.r_horiz⟩
    intro h
    let v := W.place none
    have heq : v.line 1 = v.line 0 :=
      (congrFun h 0).symm.trans (hr.horiz_zero.trans v.zero.symm)
    have hd := congrArg W.d heq
    rw [v.d_line, v.d_line, mul_one, mul_zero] at hd
    exact (ne_of_gt v.pos) hd
  · intro W V coordsW coordsV E hW hV F mapCoords compat
    exact ⟨compat.ob_horiz, compat.arr_act⟩
