import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box)

namespace RfPeriodTransport

variable {C D : Sheet} (F : C.Map D) [F.Total]

private theorem inverseExists {a : C.Arr} (ha : a.Iso) :
    ∃ i : C.Arr, i.On a.tgt a.src ∧ i.comp a = a.src.id ∧ a.comp i = a.tgt.id := by
  have ex (x : C.El) := ha.2.surj (a.tgt.id_mem x)
  choose g hg he using ex
  let b : C.El →+ C.El := {
    toFun := g
    map_zero' := by
      apply ha.1.inj (hg _) (Cut.zero_mem _)
      rw [he, map_zero, map_zero]
    map_add' := by
      intro x y
      apply ha.1.inj (hg _) (Cut.add_mem _ (hg _) (hg _))
      rw [he, map_add, map_add, he, he]
  }
  have left (x : C.El) : g (a x) = a.src.id x := by
    apply ha.1.inj (hg _) (a.src.id_mem x)
    rw [he, Ob.id_apply (a.apply_mem x), Arr.apply_id (f := a) rfl]
  have good : b ∈ C.arrows a.tgt a.src := by
    refine C.graph_rule a.tgt a.src b ?_ hg ?_
    · intro x
      change g (a.tgt.id x) = g x
      apply ha.1.inj (hg _) (hg _)
      rw [he, he, Ob.id_apply (a.tgt.id_mem x)]
    · have eq : (C.fiber a.tgt).map
          (C.inl a.tgt a.src + (C.inr a.tgt a.src).comp b) = (a.pair a.src.id).im.sg := by
        ext t
        change (∃ x ∈ a.tgt.full, a.tgt.zip a.src x (g x) = t) ↔ t ∈ (a.pair a.src.id).im
        rw [Arr.mem_im]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨g x, hg x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, he, Ob.id_apply hx,
            Ob.id_apply (hg x), Ob.tgt_id]
        · rintro ⟨x, hx, rfl⟩
          refine ⟨a x, a.apply_mem x, ?_⟩
          rw [Arr.pair_apply (f := a) (g := a.src.id) rfl, Ob.tgt_id, left]
      rw [eq]
      exact (a.pair a.src.id).im.adm
  let i : C.Arr := ⟨a.tgt, a.src, b, good⟩
  exact ⟨i, ⟨rfl, rfl⟩, Arr.extA _ _ rfl rfl left, Arr.extA _ _ rfl rfl he⟩

private theorem mapIso {a : C.Arr} (ha : a.Iso) : (F.arr a).Iso := by
  obtain ⟨i, hi, li, ri⟩ := inverseExists ha
  constructor
  · apply Arr.mono_of_left_inv (g := F.arr i)
    rw [← F.arr_compT i a hi.src.symm, li, F.arr_idT, F.src_arr]
  · apply Arr.epi_of_right_inv (g := F.arr i)
    rw [← F.arr_compT a i hi.tgt, ri, F.arr_idT, F.tgt_arr]

private theorem leftIso [C.Tensor] (X : C.Ob) {a : C.Arr} (ha : a.Iso) :
    (X.id * a).Iso := by
  obtain ⟨i, hi, li, ri⟩ := inverseExists ha
  have xx : X.id.comp X.id = X.id := Arr.comp_id rfl
  constructor
  · apply Arr.mono_of_left_inv (g := X.id * i)
    rw [← Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl hi.src.symm, xx, li,
      Tensor.src_mul, Ob.src_id, Tensor.id_mul]
  · apply Arr.epi_of_right_inv (g := X.id * i)
    rw [← Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl hi.tgt, xx, ri,
      Tensor.tgt_mul, Ob.tgt_id, Tensor.id_mul]

private theorem mapOn {a : C.Arr} {X Y : C.Ob} (ha : a.On X Y) :
    (F.arr a).On (F.ob X) (F.ob Y) :=
  ⟨(F.src_arr a).trans (congrArg F.ob ha.src), (F.tgt_arr a).trans (congrArg F.ob ha.tgt)⟩

private theorem mapZero (X Y : C.Ob) :
    F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  let a := X.zero Y
  have e : F.arr a + F.arr a = F.arr a := by
    rw [← F.arr_addT a a (Arr.Par.refl a)]
    exact congrArg F.arr (Arr.add_zero_arr a X Y)
  refine Arr.extA _ _ (F.src_arr a) (F.tgt_arr a) fun x => ?_
  have hx := Arr.congr_apply e x
  rw [Arr.add_apply (Arr.Par.refl _)] at hx
  exact add_left_cancel (hx.trans (add_zero _).symm)

variable {ι : Type}

private theorem mapSum (X Y : C.Ob) (f : ι → C.Arr) (hf : ∀ i, (f i).On X Y)
    (s : Finset ι) (x : D.El) :
    F.arr (X.sum Y s f) x = ∑ i ∈ s, F.arr (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : X.sum Y ∅ f = X.zero Y := by
      refine Arr.extA _ _ rfl rfl fun y => ?_
      rw [Ob.sum_apply (fun i _ => hf i), Finset.sum_empty, Ob.zero_apply]
    rw [e, mapZero, Ob.zero_apply, Finset.sum_empty]
  | @insert i s hi ih =>
    have hp : (f i).Par (X.sum Y s f) := ⟨(hf i).src, (hf i).tgt⟩
    have e : X.sum Y (insert i s) f = f i + X.sum Y s f := by
      refine Arr.extA _ _ (hf i).src.symm (hf i).tgt.symm fun y => ?_
      rw [Ob.sum_apply (fun j _ => hf j), Arr.add_apply hp,
        Ob.sum_apply (fun j _ => hf j), Finset.sum_insert hi]
    have hp' : (F.arr (f i)).Par (F.arr (X.sum Y s f)) :=
      (mapOn F (hf i)).par (F.arr_on (X.sum Y s f))
    rw [e, F.arr_addT _ _ hp, Arr.add_apply hp', ih, Finset.sum_insert hi]

variable [Finite ι]

private noncomputable def mappedStack (s : C.Stack ι) : D.Stack ι := by
  classical
  letI := Fintype.ofFinite ι
  refine Stack.ofElem (fun i => F.ob (s.part i)) (F.ob s.total)
    (fun i => F.arr (s.inc i)) (fun i => F.arr (s.pr i))
    (fun i => mapOn F (s.inc_on i)) (fun i => mapOn F (s.pr_on i)) ?_ ?_
  · intro i j x
    change (Arr.comp (F.arr (s.pr i)) (F.arr (s.inc j))) x = _
    rw [← F.arr_compT _ _ ((s.inc_on j).tgt.trans (s.pr_on i).src.symm)]
    by_cases h : i = j
    · subst j
      rw [s.pr_inc, F.arr_idT, if_pos rfl]
    · rw [s.pr_inc_ne h, mapZero, Ob.zero_apply, if_neg h]
  · intro x
    let f := fun i => (s.inc i).comp (s.pr i)
    have hf (i) : (f i).On s.total s.total := (s.inc_on i).comp (s.pr_on i)
    have e := mapSum F s.total s.total f hf Finset.univ x
    rw [← Ob.sumAll_eq, show s.total.sumAll s.total f = s.total.id from s.sum_inc_pr,
      F.arr_idT] at e
    refine Eq.trans ?_ e.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [F.arr_compT _ _ ((s.pr_on i).tgt.trans (s.inc_on i).src.symm), Arr.comp_apply]

private theorem prLift (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On X (s.part i)) (i : ι) :
    (s.pr i).comp (s.lift X f) = f i := by
  classical
  letI := Fintype.ofFinite ι
  refine Arr.extA _ _ (hf i).src.symm ((s.pr_on i).tgt.trans (hf i).tgt.symm) fun x => ?_
  rw [Arr.comp_apply, Stack.lift, Ob.sumAll_apply (fun j => (s.inc_on j).comp (hf j)),
    map_sum, Finset.sum_eq_single i]
  · rw [Arr.comp_apply, s.pr_inc_apply, if_pos rfl, Arr.id_apply_apply (hf i).tgt]
  · intro j _ hji
    rw [Arr.comp_apply, s.pr_inc_apply, if_neg (Ne.symm hji)]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem prExt (s : C.Stack ι) {X : C.Ob} {a b : C.Arr}
    (ha : a.On X s.total) (hb : b.On X s.total)
    (e : ∀ i, (s.pr i).comp a = (s.pr i).comp b) : a = b := by
  letI := Fintype.ofFinite ι
  refine ha.ext hb fun x _ => ?_
  calc
    a x = ∑ i, s.inc i (s.pr i (a x)) :=
      ((s.sum_inc_pr_apply _).trans (Ob.id_apply (ha.apply_mem x))).symm
    _ = ∑ i, s.inc i (s.pr i (b x)) :=
      Finset.sum_congr rfl fun i _ => congrArg (s.inc i).run (Arr.congr_apply (e i) x)
    _ = b x := (s.sum_inc_pr_apply _).trans (Ob.id_apply (hb.apply_mem x))

private theorem compareStacks (s t : C.Stack ι) (hp : ∀ i, s.part i = t.part i) :
    ∃ k : C.Arr, k.On s.total t.total ∧ k.Iso ∧ ∀ i, (t.pr i).comp k = s.pr i := by
  let k := t.lift s.total s.pr
  let l := s.lift t.total t.pr
  have hk (i) : (t.pr i).comp k = s.pr i :=
    prLift t (X := s.total) (f := s.pr)
      (fun j => ⟨(s.pr_on j).src, (s.pr_on j).tgt.trans (hp j)⟩) i
  have hl (i) : (s.pr i).comp l = t.pr i :=
    prLift s (X := t.total) (f := t.pr)
      (fun j => ⟨(t.pr_on j).src, (t.pr_on j).tgt.trans (hp j).symm⟩) i
  refine ⟨k, ⟨rfl, rfl⟩, ⟨?_, ?_⟩, hk⟩
  · apply Arr.mono_of_left_inv (g := l)
    change l.comp k = s.total.id
    refine prExt s (X := s.total) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun i => ?_
    rw [← Arr.comp_assoc, hl, hk, Arr.comp_id (s.pr_on i).src]
  · apply Arr.epi_of_right_inv (g := l)
    change k.comp l = t.total.id
    refine prExt t (X := t.total) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun i => ?_
    rw [← Arr.comp_assoc, hk, hl, Arr.comp_id (t.pr_on i).src]

private theorem mapLift (s : C.Stack ι) (t : D.Stack ι)
    (hp : ∀ i, F.ob (s.part i) = t.part i) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On X (s.part i)) :
    ∃ k : D.Arr, k.On (F.ob s.total) t.total ∧ k.Iso ∧
      t.lift (F.ob X) (fun i => F.arr (f i)) = k.comp (F.arr (s.lift X f)) := by
  obtain ⟨k, hk, ik, pk⟩ := compareStacks (mappedStack F s) t hp
  change k.On (F.ob s.total) t.total at hk
  change ∀ i, (t.pr i).comp k = F.arr (s.pr i) at pk
  refine ⟨k, hk, ik, prExt t (X := F.ob X) ⟨rfl, rfl⟩
    (hk.comp (F.arr_on (s.lift X f))) ?_⟩
  have hf' (i) : (F.arr (f i)).On (F.ob X) (t.part i) :=
    ⟨(mapOn F (hf i)).src, (mapOn F (hf i)).tgt.trans (hp i)⟩
  intro i
  rw [prLift t hf', ← Arr.comp_assoc, pk,
    ← F.arr_compT (s.pr i) (s.lift X f) (s.pr_on i).src.symm, prLift s hf]

private noncomputable def binary (X Y : C.Ob) : C.Stack Bool :=
  Stack.ofElem (fun b => cond b Y X) (X.plus Y)
    (fun b => cond b (X.inr Y) (X.inl Y)) (fun b => cond b (X.snd Y) (X.fst Y))
    (fun b => by cases b <;> exact ⟨rfl, rfl⟩)
    (fun b => by cases b <;> exact ⟨rfl, rfl⟩)
    (fun b c x => by cases b <;> cases c <;> simp)
    (fun x => by
      rw [Fintype.sum_bool, add_comm]
      exact C.pair_fst_snd X Y x)

private theorem mapCopair {f g : C.Arr} (ht : f.tgt = g.tgt) (hi : (f.copair g).Iso) :
    ((F.arr f).copair (F.arr g)).Iso := by
  obtain ⟨k, hk, ik, pk⟩ := compareStacks (binary (F.ob f.src) (F.ob g.src))
    (mappedStack F (binary f.src g.src)) (by intro i; cases i <;> rfl)
  have fst : (F.arr (f.src.fst g.src)).comp k = (F.ob f.src).fst (F.ob g.src) := pk false
  have snd : (F.arr (f.src.snd g.src)).comp k = (F.ob f.src).snd (F.ob g.src) := pk true
  have par : (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) := ⟨rfl, ht⟩
  have eq : (F.arr f).copair (F.arr g) = (F.arr (f.copair g)).comp k := by
    have mp : (F.arr (f.comp (f.src.fst g.src))).Par (F.arr (g.comp (f.src.snd g.src))) :=
      (mapOn F (show (f.comp (f.src.fst g.src)).On (f.src.plus g.src) f.tgt from
        ⟨rfl, rfl⟩)).par (mapOn F ⟨rfl, ht.symm⟩)
    unfold Arr.copair
    rw [F.arr_addT _ _ par, Arr.add_comp mp, F.arr_compT f _ rfl, F.arr_compT g _ rfl,
      Arr.comp_assoc, Arr.comp_assoc, fst, snd, F.src_arr, F.src_arr]
  rw [eq]
  exact (mapIso F hi).comp ik (hk.tgt.trans (F.src_arr (f.copair g)).symm)

variable {P : GoodSet}

private theorem mapRadial {X : C.Radial} (h : X.RadialLaws P) :
    (F.table X).RadialLaws P := by
  have mid (p q : Nat.Primes) (u v w : ℝ) :
      (X.rad p u v).tgt = (X.rad q v w).src :=
    (h.valid.rad p u v).tgt.trans (h.valid.rad q v w).src.symm
  constructor
  · exact fun e => mapOn F (h.valid e)
  · intro p u v hn
    change F.arr (X.rad p u v) = (F.ob (X.obj u)).zero (F.ob (X.obj v))
    rw [h.rad_zero hn, mapZero]
  · intro p hp u
    change F.arr (X.rad p u u) = (F.ob (X.obj u)).id
    rw [h.rad_self hp, F.arr_idT]
  · intro p u v w hu hv
    exact (F.arr_compT _ _ (mid p p u v w)).symm.trans (congrArg F.arr (h.rad_comp p hu hv))
  · intro p q u v v' w he
    exact (F.arr_compT _ _ (mid p q u v w)).symm.trans
      ((congrArg F.arr (h.rad_comm p q he)).trans (F.arr_compT _ _ (mid q p u v' w)))

private theorem mapHom {X Z : C.Radial} {m : ℝ → C.Arr}
    (hx : X.Valid) (hz : Z.Valid) (hm : X.IsHom Z m) :
    (F.table X).IsHom (F.table Z) (fun w => F.arr (m w)) := by
  refine ⟨fun i => mapOn F (hm.on i), ?_⟩
  intro e
  exact (F.arr_compT _ _ ((hx e).tgt.trans (hm.on _).src.symm)).symm.trans
    ((congrArg F.arr (hm.comm e)).trans
      (F.arr_compT _ _ ((hm.on _).tgt.trans (hz e).src.symm)))

private theorem mapLaws {Y : C.RF} (h : Y.RFLaws P) : (F.table Y).RFLaws P := by
  refine ⟨mapRadial F h.tape_laws, fun B => mapRadial F (h.slot_laws B),
    fun B => mapHom F h.tape_laws.valid (h.slot_laws B).valid (h.eval_hom B),
    fun B A => mapHom F (h.slot_laws B).valid (h.slot_laws A).valid (h.res_hom B A),
    ?_, ?_, ?_, ?_⟩
  · intro B A hn w
    exact (congrArg F.arr (h.res_zero hn w)).trans (mapZero F _ _)
  · intro B w
    exact (congrArg F.arr (h.res_self B w)).trans (F.arr_idT _)
  · intro B A D' ha hd w
    have mid := (h.valid.res B A w).tgt.trans (h.valid.res A D' w).src.symm
    exact (F.arr_compT _ _ mid).symm.trans (congrArg F.arr (h.res_comp ha hd w))
  · intro B A ha w
    have mid := (h.valid.eval B w).tgt.trans (h.valid.res B A w).src.symm
    exact (F.arr_compT _ _ mid).symm.trans (congrArg F.arr (h.res_eval ha w))

variable {W V : Coh} [W.Here] [V.Here] {φ : W.C.Map V.C} [φ.Total] {z : ℝ}

private theorem mapTape (H : Coh.PreservesRF φ z) {X : W.C.Radial} (h : X.IsTape P) :
    (φ.table X).IsTape P := by
  refine ⟨mapRadial φ h.toRadialLaws, fun w => H.neutral (h.neutral w), ?_, ?_⟩
  · intro w
    change V.r (φ.ob (X.obj w)) = (φ.table X).mult * max w 0
    rw [H.r, H.mult, h.rank, mul_right_comm]
  · intro p q hp hq hne u v hu hv
    exact mapCopair φ ((h.valid.rad p u (u + v)).tgt.trans
      (h.valid.rad q v (u + v)).tgt.symm) (h.two hp hq hne hu hv)

private theorem mapJoint (H : Coh.PreservesRF φ z) {Y : W.C.RF} (hy : Y.Valid)
    (A : ι → Box) (w : ℝ) {p : Nat.Primes} (h : (W.place p).LocalIso (Y.joint A w)) :
    (V.place p).LocalIso ((φ.table Y).joint A w) := by
  obtain ⟨k, hk, ik, eq⟩ := mapLift φ (Y.slots A w) ((φ.table Y).slots A w)
    (fun _ => rfl) (X := Y.T w) (f := fun i => Y.eval (A i) w) (fun i => hy.eval (A i) w)
  change (φ.table Y).joint A w = k.comp (φ.arr (Y.joint A w)) at eq
  have mid : (φ.arr (Y.joint A w)).tgt = k.src :=
    (φ.tgt_arr _).trans hk.src.symm
  intro d hd
  have hi := mapIso φ (h d hd)
  rw [H.redArr] at hi
  rw [eq]
  let X := (V.place p).tape d
  change (X.id * k.comp (φ.arr (Y.joint A w))).Iso
  have ec : X.id * k.comp (φ.arr (Y.joint A w)) =
      (X.id * k).comp (X.id * φ.arr (Y.joint A w)) := by
    have xx : X.id.comp X.id = X.id := Arr.comp_id rfl
    rw [← Tensor.comp_mul_comp (f := X.id) (g := X.id) rfl mid, xx]
  rw [ec]
  apply Arr.Iso.comp (leftIso X ik) hi
  change (X.id * φ.arr (Y.joint A w)).tgt = (X.id * k).src
  rw [Tensor.tgt_mul, Tensor.src_mul, mid, Ob.tgt_id, Ob.src_id]

end RfPeriodTransport

open RfPeriodTransport

theorem Conjectures.Bsd.ClosureP15RfPeriodV2 : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
    {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.PeriodRF P), (F.table Y).PeriodRF P) := by
  intro W V hw hv F ht z H P Y h
  refine ⟨⟨mapLaws F h.toBaseRF.toRFLaws, mapTape H h.tape,
    fun B w => H.bundle (h.bundle_S B w), ?_, ?_⟩, ?_⟩
  · intro B w
    change V.r (F.ob (Y.S B w)) = (F.table Y).ρ * B.mass
    rw [H.r, H.rho, h.rank_S, mul_right_comm]
  · intro p hp t ι fin A part
    exact mapJoint H h.valid A _ (h.period hp part)
  · intro B p q hp hq hne u v hu d hd
    change ((V.place p).redArr d (F.arr ((Y.slot B).rad q u v))).Iso
    rw [← H.redArr]
    exact mapIso F (h.other B hp hq hne hu d hd)
