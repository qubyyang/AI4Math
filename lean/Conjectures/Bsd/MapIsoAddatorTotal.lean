import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03.Sheet

theorem Conjectures.Bsd.MapIsoAddatorTotal : (∀ {C D : Conjectures.Bsd.SeedC03.Sheet} (F : C.Map D) [F.Total] (X Y : C.Ob), ((F.arr (X.fst Y)).pair (F.arr (X.snd Y))).Iso) := by
  intro C D F _ X Y
  have hadd (f g : C.Arr) (h : f.Par g) (x : D.El) :
      F.arr (f + g) x = F.arr f x + F.arr g x := by
    have hp : (F.arr f).Par (F.arr g) :=
      ⟨by rw [F.src_arr, F.src_arr, h.src], by rw [F.tgt_arr, F.tgt_arr, h.tgt]⟩
    rw [F.arr_addT f g h, Arr.add_apply hp]
  have hz (A B : C.Ob) (x : D.El) : F.arr (A.zero B) x = 0 := by
    have e := hadd (A.zero B) (A.zero B) ⟨rfl, rfl⟩ x
    rw [Arr.add_zero_arr] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have hs : (F.arr (X.fst Y)).src = (F.arr (X.snd Y)).src := by
    rw [F.src_arr, F.src_arr]
    rfl
  constructor
  · rw [Arr.Mono, Arr.ker_pair hs]
    apply bot_unique
    intro x hx
    rw [Cut.mem_inf, Arr.mem_ker, Arr.mem_ker] at hx
    obtain ⟨⟨hm, hp⟩, _, hq⟩ := hx
    rw [F.src_arr, Ob.src_fst] at hm
    have hsum : (X.inl Y).comp (X.fst Y) + (X.inr Y).comp (X.snd Y) =
        (X.plus Y).id := by
      refine Arr.extA _ _ rfl rfl ?_
      intro z
      rw [Arr.add_apply (f := (X.inl Y).comp (X.fst Y))
        (g := (X.inr Y).comp (X.snd Y)) ⟨rfl, rfl⟩]
      exact Ob.zip_fst_snd z
    have e := hadd ((X.inl Y).comp (X.fst Y)) ((X.inr Y).comp (X.snd Y))
      ⟨rfl, rfl⟩ x
    rw [hsum, F.arr_idT, Ob.id_apply hm, F.arr_compT _ _ rfl,
      F.arr_compT _ _ rfl, Arr.comp_apply, Arr.comp_apply, hp, hq,
      map_zero, map_zero, add_zero] at e
    exact Cut.mem_bot.mpr e
  · apply Arr.epi_iff.mpr
    intro z hzmem
    rw [Arr.tgt_pair, F.tgt_arr, F.tgt_arr, Ob.tgt_fst, Ob.tgt_snd] at hzmem
    let a := (F.ob X).fst (F.ob Y) z
    let b := (F.ob X).snd (F.ob Y) z
    have ha : a ∈ (F.ob X).full := Ob.fst_mem z
    have hb : b ∈ (F.ob Y).full := Ob.snd_mem z
    refine ⟨F.arr (X.inl Y) a + F.arr (X.inr Y) b, ?_, ?_⟩
    · rw [Arr.src_pair, F.src_arr]
      exact Cut.add_mem _ ((F.arr_on (X.inl Y)).apply_mem a)
        ((F.arr_on (X.inr Y)).apply_mem b)
    · have hc (g f : C.Arr) (h : f.tgt = g.src) (x : D.El) :
          F.arr g (F.arr f x) = F.arr (g.comp f) x := by
        rw [F.arr_compT g f h, Arr.comp_apply]
      rw [Arr.pair_apply hs, F.tgt_arr, F.tgt_arr, Ob.tgt_fst, Ob.tgt_snd,
        map_add, map_add, hc (X.fst Y) (X.inl Y) rfl, hc (X.fst Y) (X.inr Y) rfl,
        hc (X.snd Y) (X.inl Y) rfl, hc (X.snd Y) (X.inr Y) rfl,
        Ob.fst_inl, Ob.fst_inr, Ob.snd_inl, Ob.snd_inr, F.arr_idT, F.arr_idT,
        hz, hz, add_zero, zero_add, Ob.id_apply ha, Ob.id_apply hb]
      exact Ob.unzip z hzmem
