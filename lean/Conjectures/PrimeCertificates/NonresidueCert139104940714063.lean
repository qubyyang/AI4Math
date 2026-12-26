import Mathlib.Tactic.NormNum.LegendreSymbol

theorem Conjectures.PrimeCertificates.NonresidueCert139104940714063 : (¬ IsSquare (73323531121654 : ZMod 139104940714063)) := by
  have h : jacobiSym 73323531121654 139104940714063 = -1 := by
    norm_num
  simpa only [Int.cast_ofNat] using ZMod.nonsquare_of_jacobiSym_eq_neg_one h
