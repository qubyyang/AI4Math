import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet)

namespace RfBaseTransport

variable {C D : Sheet} (F : C.Map D) [F.Total]

omit [F.Total] in
private theorem mapOn {a : C.Arr} {X Y : C.Ob} (ha : a.On X Y) :
    (F.arr a).On (F.ob X) (F.ob Y) :=
  ⟨(F.src_arr a).trans (congrArg F.ob ha.src), (F.tgt_arr a).trans (congrArg F.ob ha.tgt)⟩

private theorem mapZero (X Y : C.Ob) : F.arr (X.zero Y) = (F.ob X).zero (F.ob Y) := by
  refine Arr.ext (F.src_arr _) (F.tgt_arr _) fun x => ?_
  have h := Arr.congr_apply (F.arr_addT (X.zero Y) (X.zero Y) (Arr.Par.refl _)) x
  rw [Arr.add_zero_arr, Arr.add_apply (Arr.Par.refl (F.arr (X.zero Y)))] at h
  rw [Ob.zero_apply]
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

private theorem inverseOfIso {a : C.Arr} (ha : a.Iso) :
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
  obtain ⟨i, hi, li, ri⟩ := inverseOfIso ha
  constructor
  · apply Arr.mono_of_left_inv (g := F.arr i)
    rw [← F.arr_compT i a hi.src.symm, li, F.arr_idT, F.src_arr]
  · apply Arr.epi_of_right_inv (g := F.arr i)
    rw [← F.arr_compT a i hi.tgt, ri, F.arr_idT, F.tgt_arr]

private theorem tensorPost [C.Tensor] (X : C.Ob) {a b : C.Arr}
    (mid : a.tgt = b.src) (hb : b.Iso) (ha : (X.id * a).Iso) :
    (X.id * b.comp a).Iso := by
  obtain ⟨i, hi, li, ri⟩ := inverseOfIso hb
  have mulComp (g f : C.Arr) (e : f.tgt = g.src) :
      X.id * g.comp f = (X.id * g).comp (X.id * f) := by
    have h := (inferInstance : C.Tensor).comp_mul_comp
      (f := X.id) (g := X.id) (h := g) (k := f) rfl e
    rw [Arr.comp_id (f := X.id) (X := X) rfl] at h
    exact h
  have iso : (X.id * b).Iso := by
    constructor
    · apply Arr.mono_of_left_inv (g := X.id * i)
      rw [← mulComp i b hi.src.symm, li, (inferInstance : C.Tensor).src_mul,
        Ob.src_id, (inferInstance : C.Tensor).id_mul]
    · apply Arr.epi_of_right_inv (g := X.id * i)
      rw [← mulComp b i hi.tgt, ri, (inferInstance : C.Tensor).tgt_mul,
        Ob.tgt_id, (inferInstance : C.Tensor).id_mul]
  rw [mulComp b a mid]
  exact iso.comp ha (by rw [(inferInstance : C.Tensor).tgt_mul,
    (inferInstance : C.Tensor).src_mul, Ob.tgt_id, Ob.src_id, mid])

variable {ι : Type}

private theorem sumInsert [DecidableEq ι] {X Y : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On X Y) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    X.sum Y (insert i s) f = f i + X.sum Y s f := by
  refine Arr.ext (hf i).src.symm (hf i).tgt.symm fun x => ?_
  have hp : (f i).Par (X.sum Y s f) := ⟨(hf i).src, (hf i).tgt⟩
  rw [Arr.add_apply hp, Ob.sum_apply (s := insert i s) (fun j _ => hf j),
    Ob.sum_apply (s := s) (fun j _ => hf j), Finset.sum_insert hi]

private theorem mapSum {X Y : C.Ob} {f : ι → C.Arr} (hf : ∀ i, (f i).On X Y)
    (s : Finset ι) :
    F.arr (X.sum Y s f) = (F.ob X).sum (F.ob Y) s (fun i => F.arr (f i)) := by
  classical
  have hm (i) := mapOn F (hf i)
  induction s using Finset.induction_on with
  | empty =>
    have emp {E : Sheet} {A B : E.Ob} {g : ι → E.Arr} (hg : ∀ i, (g i).On A B) :
        A.sum B ∅ g = A.zero B := by
      refine Arr.ext rfl rfl fun x => ?_
      rw [Ob.sum_apply (s := ∅) (fun i _ => hg i), Finset.sum_empty, Ob.zero_apply]
    rw [emp hf, emp hm, mapZero]
  | @insert i s hi ih =>
    have hp : (f i).Par (X.sum Y s f) := ⟨(hf i).src, (hf i).tgt⟩
    rw [sumInsert hf hi, sumInsert hm hi, F.arr_addT _ _ hp, ih]

private noncomputable def mapped [Finite ι] (s : C.Stack ι) : D.Stack ι where
  part i := F.ob (s.part i)
  total := F.ob s.total
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := mapOn F (s.inc_on i)
  pr_on i := mapOn F (s.pr_on i)
  pr_inc i := by
    rw [← F.arr_compT _ _ ((s.inc_on i).tgt.trans (s.pr_on i).src.symm),
      s.pr_inc, F.arr_idT]
  pr_inc_ne {i j} h := by
    rw [← F.arr_compT _ _ ((s.inc_on j).tgt.trans (s.pr_on i).src.symm),
      s.pr_inc_ne h, mapZero]
  sum_inc_pr := by
    let := Fintype.ofFinite ι
    have h := congrArg F.arr s.sum_inc_pr
    rw [Ob.sumAll_eq, mapSum F (fun i => (s.inc_on i).comp (s.pr_on i)), F.arr_idT] at h
    rw [Ob.sumAll_eq, ← h]
    exact congrArg ((F.ob s.total).sum (F.ob s.total) Finset.univ)
      (funext fun i => (F.arr_compT (s.inc i) (s.pr i)
        ((s.pr_on i).tgt.trans (s.inc_on i).src.symm)).symm)

variable [Finite ι]

private theorem projectLift (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On X (s.part i)) (i : ι) :
    (s.pr i).comp (s.lift X f) = f i := by
  classical
  let := Fintype.ofFinite ι
  refine Arr.ext (hf i).src.symm ((s.pr_on i).tgt.trans (hf i).tgt.symm) fun x => ?_
  rw [Arr.comp_apply, Stack.lift, Ob.sumAll_apply
    (f := fun j => (s.inc j).comp (f j)) (fun j => (s.inc_on j).comp (hf j)),
    map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · change s.pr i (s.inc i (f i x)) = f i x
    rw [s.pr_inc_apply, ite_eq_left rfl, Ob.id_apply ((hf i).apply_mem x)]
  · intro j _ hji
    change s.pr i (s.inc j (f j x)) = 0
    rw [s.pr_inc_apply, ite_eq_right hji.symm]

private theorem byProjections (s : C.Stack ι) {X : C.Ob} {a b : C.Arr}
    (ha : a.On X s.total) (hb : b.On X s.total)
    (eq : ∀ i, (s.pr i).comp a = (s.pr i).comp b) : a = b := by
  let := Fintype.ofFinite ι
  refine ha.ext hb fun x _ => ?_
  have e : ∑ i, s.inc i (s.pr i (a x)) = ∑ i, s.inc i (s.pr i (b x)) :=
    Finset.sum_congr rfl fun i _ => congrArg (s.inc i).run (Arr.congr_apply (eq i) x)
  rwa [s.sum_inc_pr_apply, s.sum_inc_pr_apply, Ob.id_apply (ha.apply_mem x),
    Ob.id_apply (hb.apply_mem x)] at e

private theorem compareStacks (s t : C.Stack ι) (hp : ∀ i, s.part i = t.part i) :
    ∃ b : C.Arr, b.On s.total t.total ∧ b.Iso ∧
      ∀ i, (t.pr i).comp b = s.pr i := by
  have proj (u v : C.Stack ι) (e : ∀ i, u.part i = v.part i) (i : ι) :
      (v.pr i).comp (v.lift u.total u.pr) = u.pr i :=
    projectLift v (f := u.pr) (fun j => ⟨(u.pr_on j).src, (u.pr_on j).tgt.trans (e j)⟩) i
  have inv (u v : C.Stack ι) (e : ∀ i, u.part i = v.part i) :
      (u.lift v.total v.pr).comp (v.lift u.total u.pr) = u.total.id := by
    refine byProjections u (X := u.total) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun i => ?_
    rw [← Arr.comp_assoc, proj v u (fun j => (e j).symm), proj u v e,
      Arr.comp_id (u.pr_on i).src]
  exact ⟨t.lift s.total s.pr, ⟨rfl, rfl⟩,
    ⟨Arr.mono_of_left_inv (g := s.lift t.total t.pr) (inv s t hp),
      Arr.epi_of_right_inv (g := s.lift t.total t.pr) (inv t s fun i => (hp i).symm)⟩,
    proj s t hp⟩

private noncomputable def binary (X Y : C.Ob) : C.Stack Bool :=
  Stack.ofElem (fun b => cond b Y X) (X.plus Y)
    (fun b => cond b (X.inr Y) (X.inl Y)) (fun b => cond b (X.snd Y) (X.fst Y))
    (fun b => by cases b <;> exact ⟨rfl, rfl⟩)
    (fun b => by cases b <;> exact ⟨rfl, rfl⟩)
    (fun b c x => by cases b <;> cases c <;> simp)
    (fun x => by
      rw [Fintype.sum_bool, add_comm]
      exact C.pair_fst_snd X Y x)

private theorem mapCopair {f g : C.Arr} (ht : f.tgt = g.tgt) (h : (f.copair g).Iso) :
    ((F.arr f).copair (F.arr g)).Iso := by
  obtain ⟨b, hb, ib, pr⟩ := compareStacks (binary (F.ob f.src) (F.ob g.src))
    (mapped F (binary f.src g.src)) (fun i => by cases i <;> rfl)
  have p : (F.arr (f.src.fst g.src)).comp b = (F.ob f.src).fst (F.ob g.src) := pr false
  have q : (F.arr (f.src.snd g.src)).comp b = (F.ob f.src).snd (F.ob g.src) := pr true
  have e : (F.arr (f.copair g)).comp b = (F.arr f).copair (F.arr g) := by
    have hp : (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) := ⟨rfl, ht⟩
    have hm := (F.arr_on (f.comp (f.src.fst g.src))).par
      (show (F.arr (g.comp (f.src.snd g.src))).On
        (F.ob (f.comp (f.src.fst g.src)).src) (F.ob (f.comp (f.src.fst g.src)).tgt) from
        mapOn F ⟨hp.src.symm, hp.tgt.symm⟩)
    unfold Arr.copair
    rw [F.arr_addT _ _ hp, Arr.add_comp hm, F.arr_compT f (f.src.fst g.src) rfl,
      F.arr_compT g (f.src.snd g.src) rfl, Arr.comp_assoc, Arr.comp_assoc, p, q,
      F.src_arr f, F.src_arr g]
  rw [← e]
  refine (mapIso F h).comp ib ?_
  rw [F.src_arr (f.copair g)]
  exact hb.tgt

private theorem mapLift (s : C.Stack ι) (t : D.Stack ι)
    (hp : ∀ i, F.ob (s.part i) = t.part i) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On X (s.part i)) :
    ∃ b : D.Arr, (F.arr (s.lift X f)).tgt = b.src ∧ b.Iso ∧
      t.lift (F.ob X) (fun i => F.arr (f i)) = b.comp (F.arr (s.lift X f)) := by
  obtain ⟨b, hb, ib, pr⟩ := compareStacks (mapped F s) t hp
  have ha : (F.arr (s.lift X f)).On (F.ob X) (mapped F s).total := F.arr_on _
  refine ⟨b, ha.tgt.trans hb.src.symm, ib, byProjections t ⟨rfl, rfl⟩ (hb.comp ha) ?_⟩
  have hm (i) : (F.arr (f i)).On (F.ob X) (t.part i) := by
    rw [← hp i]
    exact mapOn F (hf i)
  intro i
  rw [projectLift t hm, ← Arr.comp_assoc, pr]
  change F.arr (f i) = (F.arr (s.pr i)).comp (F.arr (s.lift X f))
  rw [← F.arr_compT (s.pr i) (s.lift X f) (s.pr_on i).src.symm, projectLift s hf]

private theorem mapRadial {P : GoodSet} {X : C.Radial} (h : X.RadialLaws P) :
    (F.table X).RadialLaws P := by
  refine ⟨fun e => mapOn F (h.valid e), ?_, ?_, ?_, ?_⟩
  · intro p u v hn
    rw [Table.rad_table, h.rad_zero hn, mapZero]
    rfl
  · intro p hp u
    rw [Table.rad_table, h.rad_self hp, F.arr_idT]
    rfl
  · intro p u v w hu hv
    simp only [Table.rad_table]
    rw [← F.arr_compT _ _ ((h.valid.rad p u v).tgt.trans (h.valid.rad p v w).src.symm),
      h.rad_comp p hu hv]
  · intro p q u v v' w e
    simp only [Table.rad_table]
    rw [← F.arr_compT _ _ ((h.valid.rad p u v).tgt.trans (h.valid.rad q v w).src.symm),
      ← F.arr_compT _ _ ((h.valid.rad q u v').tgt.trans (h.valid.rad p v' w).src.symm),
      h.rad_comm p q e]

private theorem mapHom {X Y : C.Radial} {m : ℝ → C.Arr} (hx : X.Valid) (hy : Y.Valid)
    (h : X.IsHom Y m) : (F.table X).IsHom (F.table Y) (fun w => F.arr (m w)) := by
  refine Table.isHom_radial (fun w => mapOn F (h.on w)) ?_
  intro p u v
  rw [Table.rad_table, Table.rad_table,
    ← F.arr_compT _ _ ((hx.rad p u v).tgt.trans (h.on v).src.symm),
    ← F.arr_compT _ _ ((h.on u).tgt.trans (hy.rad p u v).src.symm), h.rad]

private theorem mapLaws {P : GoodSet} {Y : C.RF} (h : Y.RFLaws P) :
    (F.table Y).RFLaws P := by
  refine ⟨mapRadial F h.tape_laws, fun B => mapRadial F (h.slot_laws B),
    fun B => mapHom F h.tape_laws.valid (h.slot_laws B).valid (h.eval_hom B),
    fun B A => mapHom F (h.slot_laws B).valid (h.slot_laws A).valid (h.res_hom B A),
    ?_, ?_, ?_, ?_⟩
  · intro B A hn w
    rw [Table.res_table, h.res_zero hn, mapZero, Table.S_table, Table.S_table]
  · intro B w
    rw [Table.res_table, h.res_self, F.arr_idT, Table.S_table]
  · intro B A D ha hd w
    simp only [Table.res_table]
    rw [← F.arr_compT _ _ ((h.valid.res B A w).tgt.trans (h.valid.res A D w).src.symm),
      h.res_comp ha hd]
  · intro B A ha w
    simp only [Table.res_table, Table.eval_table]
    rw [← F.arr_compT _ _ ((h.valid.eval B w).tgt.trans (h.valid.res B A w).src.symm),
      h.res_eval ha]

end RfBaseTransport

open RfBaseTransport

theorem Conjectures.Bsd.ClosureP15RfBaseV2 : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
    {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.BaseRF P), (F.table Y).BaseRF P) := by
  intro W V hw hv F ht z H P Y h
  have laws := mapLaws F h.toRFLaws
  refine ⟨laws, ⟨laws.tape_laws, fun w => H.neutral (h.tape.neutral w), ?_, ?_⟩,
    fun B w => H.bundle (h.bundle_S B w), ?_, ?_⟩
  · intro w
    change V.r (F.ob (Y.T w)) = (F.table Y).ρ * max w 0
    rw [H.r, h.rank_T, H.rho, mul_right_comm]
  · intro p q hp hq hpq u v hu hv
    exact mapCopair F ((h.tape.valid.rad p u (u + v)).tgt.trans
      (h.tape.valid.rad q v (u + v)).tgt.symm) (h.tape.two hp hq hpq hu hv)
  · intro B w
    rw [Table.S_table, H.r, h.rank_S, H.rho, mul_right_comm]
  · intro p hp r ι fi A part d hd
    let w := r * Conjectures.Bsd.SeedC07.logPrime p
    obtain ⟨b, mid, ib, eq⟩ := mapLift F (Y.slots A w) ((F.table Y).slots A w)
      (fun _ => rfl) (X := Y.T w) (f := fun i => Y.eval (A i) w)
      (fun i => h.valid.eval (A i) w)
    have e : (F.table Y).joint A w = b.comp (F.arr (Y.joint A w)) := eq
    have localIso : ((V.place p).redArr d (F.arr (Y.joint A w))).Iso := by
      rw [← H.redArr]
      exact mapIso F (h.period hp part d hd)
    change ((V.place p).redArr d ((F.table Y).joint A w)).Iso
    rw [e]
    exact tensorPost ((V.place p).tape d) mid ib localIso
