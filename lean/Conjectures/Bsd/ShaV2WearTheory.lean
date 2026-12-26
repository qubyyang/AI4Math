import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2

theorem Conjectures.Bsd.ShaV2WearTheory : (Conjectures.Bsd.ShaInitialV2.W5.WearTheory) := by
  constructor
  intro u S P _room _menu book C _hC _thin
  exfalso
  -- The self-restriction is the identity, but the gauge book also identifies it
  -- with the realization of the zero morphism.
  let s := S.toCabinet.long 0
  let X := u.z.X (W4.Play.lip s.val)
  let link := (book.slip s).cold
  have hmap : link.map link (W2.HX.HXSys.Obj.Hom.zero X X) = S.res s s :=
    book.res (s := s) (t := s) ⟨rfl, le_rfl⟩ _
  have hzero (x : (S.slot s).obj) : x = 0 := by
    calc
      x = S.res s s x := (W5.CabinetExt.res_self_apply S.toCabinet s x).symm
      _ = link.map link (W2.HX.HXSys.Obj.Hom.zero X X) x :=
        (DFunLike.congr_fun hmap x).symm
      _ = 0 := by
        change link.iso.hom 0 = 0
        exact map_zero _
  have hcuts : (⊤ : (S.slot s).obj.Cut) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x _
    exact Stage.Obj.Cut.mem_bot.mpr (hzero x)
  have hvol : (S.slot s).obj.vol = 0 := by
    rw [← Stage.Obj.len_top, hcuts, Stage.Obj.Cut.len_bot]
  have hwidth : s.val.width = 0 := (S.slot_vol s).symm.trans hvol
  exact (ne_of_gt (mul_pos s.val.t_pos s.val.toBand.ell_pos)) hwidth
