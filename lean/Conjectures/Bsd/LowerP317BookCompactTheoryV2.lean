import Mathlib
import Conjectures.Bsd.ClosureLowerAccelV1

theorem Conjectures.Bsd.LowerP317BookCompactTheoryV2 : (Conjectures.Bsd.LowerAccelV1.Repaired.BookCompactTheoryFixed) := by
  intro ι U _ W _ V _ L hbook
  exact ⟨({
    bit := L.bit_tgt
    neutral := L.neutral_lim L.neutral_src
    rank := tendsto_nhds_unique_of_eventuallyEq L.rank_lim tendsto_const_nhds L.rank_src
    perm := L.perm
    perm_on := L.perm_on
    perm_iso := L.perm_iso
    perm_refl := L.perm_refl
    perm_trans := L.perm_trans
    perm_par := L.perm_par
    perm_swap := L.perm_swap
    page := fun n => L.page_lim n hbook
    perm_read := fun {n α} g {f} hf t => L.perm_read hbook g (f := f) hf t
    read_pad := fun {n m k α} h {f} hf t => L.read_pad hbook h (f := f) hf t
  } : Conjectures.Bsd.BookV2.Book V)⟩
