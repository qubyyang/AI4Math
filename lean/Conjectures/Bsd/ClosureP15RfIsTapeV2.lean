import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet

namespace TapeTransport

variable {C D : Sheet}

private theorem inverse {f : C.Arr} (i : f.Iso) :
    ∃ g : C.Arr, g.On f.tgt f.src ∧ g.comp f = f.src.id ∧ f.comp g = f.tgt.id := by
  have ex (y : C.El) := i.epi.surj (f.tgt.id_mem y)
  choose v mem eq using ex
  have uniq (y x : C.El) (hx : x ∈ f.src.full) (he : f x = f.tgt.id y) :
      v y = x := i.mono.inj (mem y) hx ((eq y).trans he.symm)
  let a : C.El →+ C.El := {
    toFun := v
    map_zero' := uniq 0 0 (Cut.zero_mem _) (by rw [map_zero, map_zero])
    map_add' := fun y z => uniq _ _ (Cut.add_mem _ (mem y) (mem z))
      (by rw [map_add, eq, eq, map_add])
  }
  have left (x : C.El) : v (f x) = f.src.id x :=
    uniq _ _ (f.src.id_mem x) (by rw [f.apply_id rfl, Ob.id_apply (f.apply_mem x)])
  have good : a ∈ C.arrows f.tgt f.src := by
    apply C.graph_rule
    · intro y
      change v (f.tgt.id y) = v y
      exact uniq _ _ (mem y) (by rw [Ob.id_apply (f.tgt.id_mem y), eq])
    · exact mem
    · have e : (C.fiber f.tgt).map
          (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp a) =
          (f.pair f.src.id).im.sg := by
        ext z
        change (∃ y ∈ f.tgt.full, f.tgt.zip f.src y (v y) = z) ↔
          z ∈ (f.pair f.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨v y, mem y, ?_⟩
          rw [Arr.pair_apply (f := f) (g := f.src.id) rfl, eq, Ob.id_apply hy,
            Ob.id_apply (mem y)]
          rfl
        · rintro ⟨x, hx, rfl⟩
          refine ⟨f x, f.apply_mem x, ?_⟩
          rw [left, Arr.pair_apply (f := f) (g := f.src.id) rfl]
          <;> rfl
      rw [e]
      exact (f.pair f.src.id).im.adm
  exact ⟨⟨f.tgt, f.src, a, good⟩, ⟨rfl, rfl⟩, Arr.ext rfl rfl left, Arr.ext rfl rfl eq⟩

variable (F : C.Map D) [F.Total]

private theorem mapIso {f : C.Arr} (i : f.Iso) : (F.arr f).Iso := by
  obtain ⟨g, hg, l, r⟩ := inverse i
  have hl := congrArg F.arr l
  have hr := congrArg F.arr r
  rw [F.arr_compT g f hg.src.symm, F.arr_idT, ← F.src_arr] at hl
  rw [F.arr_compT f g hg.tgt, F.arr_idT, ← F.tgt_arr] at hr
  constructor
  · apply Arr.mono_iff.mpr
    intro x hx he
    have t := Arr.congr_apply hl x
    rw [Arr.comp_apply, he, map_zero, Ob.id_apply hx] at t
    exact t.symm
  · apply Arr.epi_iff.mpr
    intro y hy
    refine ⟨F.arr g y, ?_, ?_⟩
    · rw [F.src_arr, ← hg.tgt, ← F.tgt_arr]
      exact (F.arr g).apply_mem y
    · exact (Arr.congr_apply hr y).trans (Ob.id_apply hy)

private theorem mapZero (A B : C.Ob) : F.arr (A.zero B) = (F.ob A).zero (F.ob B) := by
  refine Arr.ext (F.src_arr _) (F.tgt_arr _) fun x => ?_
  have t := Arr.congr_apply (F.arr_addT (A.zero B) (A.zero B) ⟨rfl, rfl⟩) x
  rw [Arr.add_zero_arr, Arr.add_apply (f := F.arr (A.zero B))
    (g := F.arr (A.zero B)) ⟨rfl, rfl⟩] at t
  rw [Ob.zero_apply]
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

private theorem copairEval {f g : C.Arr} (t : f.tgt = g.tgt) (x : C.El) :
    f.copair g x = f (f.src.fst g.src x) + g (f.src.snd g.src x) :=
  Arr.add_apply (f := f.comp (f.src.fst g.src)) (g := g.comp (f.src.snd g.src))
    ⟨rfl, t⟩ x

private theorem mapCopair {f g : C.Arr} (t : f.tgt = g.tgt) (i : (f.copair g).Iso) :
    ((F.arr f).copair (F.arr g)).Iso := by
  have t' : (F.arr f).tgt = (F.arr g).tgt := by rw [F.tgt_arr, F.tgt_arr, t]
  have k := mapIso F i
  constructor
  · apply Arr.mono_iff.mpr
    intro z hz he
    let L := f.src.inl g.src
    let R := f.src.inr g.src
    let A := f.src.fst g.src
    let B := f.src.snd g.src
    have kl : (f.copair g).comp L = f := by
      refine Arr.ext rfl rfl fun x => ?_
      rw [Arr.comp_apply, copairEval t]
      unfold L
      rw [Ob.fst_inl_apply, Ob.snd_inl_apply, map_zero, add_zero, f.apply_id rfl]
    have kr : (f.copair g).comp R = g := by
      refine Arr.ext rfl t fun x => ?_
      rw [Arr.comp_apply, copairEval t]
      unfold R
      rw [Ob.fst_inr_apply, Ob.snd_inr_apply, map_zero, zero_add, g.apply_id rfl]
    let x := (F.arr f).src.fst (F.arr g).src z
    let y := (F.arr f).src.snd (F.arr g).src z
    have hx : (F.ob f.src).id x = x := by
      rw [← F.src_arr]
      exact Ob.id_apply (Ob.fst_mem z)
    have hy : (F.ob g.src).id y = y := by
      rw [← F.src_arr]
      exact Ob.id_apply (Ob.snd_mem z)
    have hsum : F.arr L x + F.arr R y = 0 := by
      apply Arr.mono_iff.mp k.mono
      · apply Cut.add_mem
        · rw [F.src_arr, show (f.copair g).src = L.tgt from rfl, ← F.tgt_arr]
          exact (F.arr L).apply_mem x
        · rw [F.src_arr, show (f.copair g).src = R.tgt from rfl, ← F.tgt_arr]
          exact (F.arr R).apply_mem y
      · rw [map_add, ← Arr.comp_apply (F.arr (f.copair g)) (F.arr L),
          ← Arr.comp_apply (F.arr (f.copair g)) (F.arr R),
          ← F.arr_compT (f.copair g) L rfl, ← F.arr_compT (f.copair g) R rfl, kl, kr]
        rw [copairEval t'] at he
        exact he
    have xx := congrArg (F.arr A).run hsum
    have yy := congrArg (F.arr B).run hsum
    rw [map_add, map_zero, ← Arr.comp_apply (F.arr A) (F.arr L),
      ← Arr.comp_apply (F.arr A) (F.arr R), ← F.arr_compT A L rfl,
      ← F.arr_compT A R rfl, show A.comp L = f.src.id from Ob.fst_inl,
      show A.comp R = g.src.zero f.src from Ob.fst_inr, F.arr_idT,
      mapZero, Ob.zero_apply, add_zero, hx] at xx
    rw [map_add, map_zero, ← Arr.comp_apply (F.arr B) (F.arr L),
      ← Arr.comp_apply (F.arr B) (F.arr R), ← F.arr_compT B L rfl,
      ← F.arr_compT B R rfl, show B.comp L = f.src.zero g.src from Ob.snd_inl,
      show B.comp R = g.src.id from Ob.snd_inr, F.arr_idT,
      mapZero, Ob.zero_apply, zero_add, hy] at yy
    have hz' : (F.arr f).src.zip (F.arr g).src x y = z := Ob.unzip z hz
    rw [← hz', xx, yy, Ob.zip_zero_zero]
  · apply Arr.epi_iff.mpr
    intro z hz
    have ht : (F.arr (f.copair g)).tgt = (F.arr f).tgt := by
      rw [F.tgt_arr, F.tgt_arr]
      rfl
    obtain ⟨u, _, hu⟩ := k.epi.surj (y := z) (by rw [ht]; exact hz)
    let A := f.src.fst g.src
    let B := f.src.snd g.src
    refine ⟨(F.arr f).src.zip (F.arr g).src (F.arr A u) (F.arr B u), Ob.zip_mem _ _, ?_⟩
    rw [copairEval t', Ob.fst_zip, Ob.snd_zip, Arr.apply_id (f := F.arr f) rfl,
      Arr.apply_id (f := F.arr g) rfl]
    have par : (F.arr (f.comp A)).Par (F.arr (g.comp B)) :=
      ⟨by rw [F.src_arr, F.src_arr]; rfl,
       by rw [F.tgt_arr, F.tgt_arr, Arr.tgt_comp, Arr.tgt_comp, t]⟩
    change F.arr (f.comp A + g.comp B) u = z at hu
    rw [F.arr_addT (f.comp A) (g.comp B) ⟨rfl, t⟩, Arr.add_apply par, F.arr_compT f A rfl,
      F.arr_compT g B rfl] at hu
    exact hu

end TapeTransport

theorem Conjectures.Bsd.ClosureP15RfIsTapeV2 : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
    {P : Conjectures.Bsd.SeedC04.GoodSet} {X : W.C.Radial} (h : X.IsTape P), (F.table X).IsTape P) := by
  intro W V _ _ F _ z H P X h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun w => H.neutral (h.neutral w), ?_, ?_⟩
  · intro e
    exact ⟨(F.src_arr _).trans (congrArg F.ob (h.valid e).src),
      (F.tgt_arr _).trans (congrArg F.ob (h.valid e).tgt)⟩
  · intro p u v hn
    rw [Table.rad_table, h.rad_zero hn, TapeTransport.mapZero]
    rfl
  · intro p hp u
    rw [Table.rad_table, h.rad_self hp, F.arr_idT]
    rfl
  · intro p u v w hu hv
    have m := (h.valid.rad p u v).tgt.trans (h.valid.rad p v w).src.symm
    rw [Table.rad_table, Table.rad_table, Table.rad_table,
      ← F.arr_compT _ _ m, h.rad_comp p hu hv]
  · intro p q u v v' w he
    have m := (h.valid.rad p u v).tgt.trans (h.valid.rad q v w).src.symm
    have n := (h.valid.rad q u v').tgt.trans (h.valid.rad p v' w).src.symm
    rw [Table.rad_table, Table.rad_table, Table.rad_table, Table.rad_table,
      ← F.arr_compT _ _ m, ← F.arr_compT _ _ n, h.rad_comm p q he]
  · intro w
    rw [H.mult, Map.obj_table, H.r, h.rank, mul_right_comm]
  · intro p q hp hq hpq u v hu hv
    exact TapeTransport.mapCopair F
      ((h.valid.rad p u (u + v)).tgt.trans (h.valid.rad q v (u + v)).tgt.symm)
      (h.two hp hq hpq hu hv)
