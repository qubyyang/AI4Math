import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Exact3

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet Box)

namespace RfSharpTransport

variable {C D : Sheet}

private theorem inverseExists {f : C.Arr} (hf : f.Iso) :
    ∃ g : C.Arr, g.On f.tgt f.src ∧ g.comp f = f.src.id ∧ f.comp g = f.tgt.id := by
  have sur (y : C.El) := hf.epi.surj (f.tgt.id_mem y)
  choose a ha ea using sur
  have unique (y : C.El) {x : C.El} (hx : x ∈ f.src.full) (e : f x = f.tgt.id y) :
      a y = x := hf.mono.inj (ha y) hx ((ea y).trans e.symm)
  let b : C.El →+ C.El := {
    toFun := a
    map_zero' := unique 0 (Cut.zero_mem _) (by rw [map_zero, map_zero])
    map_add' := fun x y => unique _ (Cut.add_mem _ (ha x) (ha y))
      (by rw [map_add, ea, ea, map_add])
  }
  have left (x : C.El) : a (f x) = f.src.id x :=
    unique _ (f.src.id_mem x) (by rw [Arr.apply_id (f := f) rfl, Ob.id_apply (f.apply_mem x)])
  have good : b ∈ C.arrows f.tgt f.src := by
    refine C.graph_rule _ _ b ?_ ha ?_
    · intro y
      change a (f.tgt.id y) = a y
      exact unique _ (ha y) (by rw [ea, Ob.id_apply (f.tgt.id_mem y)])
    · have eq : (C.fiber f.tgt).map (C.inl f.tgt f.src + (C.inr f.tgt f.src).comp b) =
          (f.pair f.src.id).im.sg := by
        ext z
        change (∃ y ∈ f.tgt.full, f.tgt.zip f.src y (a y) = z) ↔
          ∃ x ∈ f.src.full, (f.pair f.src.id) x = z
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨a y, ha y, ?_⟩
          rw [Arr.pair_apply (f := f) (g := f.src.id) rfl, ea, Ob.id_apply hy,
            Ob.id_apply (ha y)] <;> rfl
        · rintro ⟨x, hx, rfl⟩
          refine ⟨f x, f.apply_mem x, ?_⟩
          rw [left, Arr.pair_apply (f := f) (g := f.src.id) rfl] <;> rfl
      rw [eq]
      exact (f.pair f.src.id).im.adm
  exact ⟨⟨_, _, b, good⟩, ⟨rfl, rfl⟩, Arr.ext rfl rfl left, Arr.ext rfl rfl ea⟩

private theorem tensorIso [C.Tensor] (A : C.Ob) {f : C.Arr} (hf : f.Iso) :
    (A.id * f).Iso := by
  obtain ⟨g, hg, l, r⟩ := inverseExists hf
  let t := (inferInstance : C.Tensor)
  constructor
  · apply Arr.mono_of_left_inv (g := A.id * g)
    rw [← t.comp_mul_comp (f := A.id) (g := A.id) (h := g) (k := f) rfl hg.src.symm,
      l, Arr.comp_id (f := A.id) (X := A) rfl, t.src_mul, t.id_mul] <;> rfl
  · apply Arr.epi_of_right_inv (g := A.id * g)
    rw [← t.comp_mul_comp (f := A.id) (g := A.id) (h := f) (k := g) rfl hg.tgt,
      r, Arr.comp_id (f := A.id) (X := A) rfl, t.tgt_mul, t.id_mul] <;> rfl

variable (F : C.Map D) [F.Total]

omit [F.Total] in
private theorem onMap {f : C.Arr} {A B : C.Ob} (h : f.On A B) :
    (F.arr f).On (F.ob A) (F.ob B) :=
  ⟨(F.src_arr f).trans (congrArg F.ob h.src), (F.tgt_arr f).trans (congrArg F.ob h.tgt)⟩

private theorem mapIso {f : C.Arr} (h : f.Iso) : (F.arr f).Iso := by
  obtain ⟨g, hg, l, r⟩ := inverseExists h
  constructor
  · apply Arr.mono_of_left_inv (g := F.arr g)
    rw [← F.arr_compT g f hg.src.symm, l, F.arr_idT, F.src_arr]
  · apply Arr.epi_of_right_inv (g := F.arr g)
    rw [← F.arr_compT f g hg.tgt, r, F.arr_idT, F.tgt_arr]

private theorem mapZero (A B : C.Ob) : F.arr (A.zero B) = (F.ob A).zero (F.ob B) := by
  let f := A.zero B
  have e := F.arr_addT f f (Arr.Par.refl f)
  have ef : f + f = f := Arr.add_zero_arr f A B
  rw [ef] at e
  refine Arr.ext (F.src_arr f) (F.tgt_arr f) ?_
  intro x
  have ex := Arr.congr_apply e x
  rw [Arr.add_apply (Arr.Par.refl _)] at ex
  change F.arr f x = 0
  exact add_left_cancel (ex.symm.trans (add_zero (F.arr f x)).symm)

private theorem mapComp {f g : C.Arr} {A B E : C.Ob} (hg : g.On B E) (hf : f.On A B) :
    (F.arr g).comp (F.arr f) = F.arr (g.comp f) :=
  (F.arr_compT _ _ (hf.tgt.trans hg.src.symm)).symm

private theorem pairEpi (A B : C.Ob) :
    ((F.arr (A.fst B)).pair (F.arr (A.snd B))).Epi := by
  let p := F.arr (A.fst B)
  let q := F.arr (A.snd B)
  let i := F.arr (A.inl B)
  let j := F.arr (A.inr B)
  have ps : p.src = F.ob (A.plus B) := F.src_arr _
  have qs : q.src = F.ob (A.plus B) := F.src_arr _
  have pt : p.tgt = F.ob A := F.tgt_arr _
  have qt : q.tgt = F.ob B := F.tgt_arr _
  have pi : p.comp i = (F.ob A).id := by
    rw [show p.comp i = F.arr ((A.fst B).comp (A.inl B)) from
      (F.arr_compT (A.fst B) (A.inl B) rfl).symm, Ob.fst_inl, F.arr_idT]
  have pj : p.comp j = (F.ob B).zero (F.ob A) := by
    rw [show p.comp j = F.arr ((A.fst B).comp (A.inr B)) from
      (F.arr_compT (A.fst B) (A.inr B) rfl).symm, Ob.fst_inr, mapZero]
  have qi : q.comp i = (F.ob A).zero (F.ob B) := by
    rw [show q.comp i = F.arr ((A.snd B).comp (A.inl B)) from
      (F.arr_compT (A.snd B) (A.inl B) rfl).symm, Ob.snd_inl, mapZero]
  have qj : q.comp j = (F.ob B).id := by
    rw [show q.comp j = F.arr ((A.snd B).comp (A.inr B)) from
      (F.arr_compT (A.snd B) (A.inr B) rfl).symm, Ob.snd_inr, F.arr_idT]
  change (p.pair q).Epi
  apply Arr.epi_iff.mpr
  intro z hz
  rw [Arr.tgt_pair, pt, qt] at hz
  let x := (F.ob A).fst (F.ob B) z
  let y := (F.ob A).snd (F.ob B) z
  refine ⟨i x + j y, ?_, ?_⟩
  · rw [Arr.src_pair, ps]
    exact Cut.add_mem _ ((onMap F (f := A.inl B) (A := A) (B := A.plus B)
      ⟨rfl, rfl⟩).apply_mem x) ((onMap F (f := A.inr B) (A := B) (B := A.plus B)
      ⟨rfl, rfl⟩).apply_mem y)
  · rw [Arr.pair_apply (ps.trans qs.symm), pt, qt, map_add, map_add,
      ← Arr.comp_apply p i, ← Arr.comp_apply p j, ← Arr.comp_apply q i, ← Arr.comp_apply q j,
      pi, pj, qi, qj, Ob.zero_apply, Ob.zero_apply, add_zero, zero_add,
      Ob.zip_id_left, Ob.zip_id_right]
    exact Ob.unzip z hz

private theorem mapCopair {f g : C.Arr} (ht : f.tgt = g.tgt) (h : (f.copair g).Iso) :
    ((F.arr f).copair (F.arr g)).Iso := by
  let p := F.arr (f.src.fst g.src)
  let q := F.arr (f.src.snd g.src)
  let k := p.pair q
  let l := (F.arr f).copair (F.arr g)
  have ps : p.src = q.src :=
    (F.src_arr (f.src.fst g.src)).trans (F.src_arr (f.src.snd g.src)).symm
  have pt : p.tgt = (F.arr f).src := (F.tgt_arr (f.src.fst g.src)).trans (F.src_arr f).symm
  have qt : q.tgt = (F.arr g).src := (F.tgt_arr (f.src.snd g.src)).trans (F.src_arr g).symm
  have mid : k.tgt = l.src := by
    change p.tgt.plus q.tgt = (F.arr f).src.plus (F.arr g).src
    rw [pt, qt]
  have tgt : (F.arr f).tgt = (F.arr g).tgt :=
    (F.tgt_arr f).trans ((congrArg F.ob ht).trans (F.tgt_arr g).symm)
  have eq : l.comp k = F.arr (f.copair g) := by
    unfold l Arr.copair
    rw [F.arr_addT _ _ (show (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src))
        from ⟨rfl, ht⟩), F.arr_compT f (f.src.fst g.src) rfl,
      F.arr_compT g (f.src.snd g.src) rfl]
    change ((F.arr f).copair (F.arr g)).comp (p.pair q) =
      (F.arr f).comp p + (F.arr g).comp q
    refine Arr.ext rfl rfl ?_
    intro x
    rw [Arr.comp_apply, Arr.pair_apply ps, pt, qt]
    unfold Arr.copair
    rw [Arr.add_apply (f := (F.arr f).comp ((F.arr f).src.fst (F.arr g).src))
        (g := (F.arr g).comp ((F.arr f).src.snd (F.arr g).src)) ⟨rfl, tgt⟩,
      Arr.add_apply (f := (F.arr f).comp p) (g := (F.arr g).comp q) ⟨ps, tgt⟩,
      Arr.comp_apply, Arr.comp_apply, Ob.fst_zip, Ob.snd_zip,
      Arr.apply_id (f := F.arr f) rfl, Arr.apply_id (f := F.arr g) rfl] <;> rfl
  have iso : (l.comp k).Iso := by
    rw [eq]
    exact mapIso F h
  have ek : k.Epi := pairEpi F _ _
  refine ⟨Arr.mono_iff.mpr ?_, Arr.Epi.of_comp iso.epi⟩
  intro x hx he
  obtain ⟨y, hy, rfl⟩ := ek.surj (show x ∈ k.tgt.full by rw [mid]; exact hx)
  have hy0 := (Arr.mono_iff (f := l.comp k)).mp iso.mono hy he
  rw [hy0, map_zero]

variable {ι : Type}

private theorem sumInsert [DecidableEq ι] {A B : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On A B) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    A.sum B (insert i s) f = f i + A.sum B s f := by
  refine Arr.ext (hf i).src.symm (hf i).tgt.symm ?_
  intro x
  rw [Ob.sum_apply (f := f) (s := insert i s) (fun j _ => hf j), Finset.sum_insert hi,
    Arr.add_apply (f := f i) (g := A.sum B s f) ⟨(hf i).src, (hf i).tgt⟩,
    Ob.sum_apply (f := f) (s := s) (fun j _ => hf j)]

private theorem sumEmpty (A B : C.Ob) (f : ι → C.Arr) :
    A.sum B ∅ f = A.zero B := by
  refine Arr.ext rfl rfl ?_
  intro x
  rw [Ob.sum_apply (f := f) (s := ∅) (X := A) (Y := B) (by simp),
    Finset.sum_empty, Ob.zero_apply]

private theorem mapSum {A B : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On A B) (s : Finset ι) :
    F.arr (A.sum B s f) = (F.ob A).sum (F.ob B) s (fun i => F.arr (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sumEmpty, sumEmpty, mapZero]
  | @insert i s hi ih =>
    rw [sumInsert hf hi, sumInsert (f := fun j => F.arr (f j)) (fun j => onMap F (hf j)) hi,
      F.arr_addT _ _ (show (f i).Par (A.sum B s f) from ⟨(hf i).src, (hf i).tgt⟩), ih]

variable [Finite ι]

private theorem mapSumAll {A B : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On A B) :
    F.arr (A.sumAll B f) = (F.ob A).sumAll (F.ob B) (fun i => F.arr (f i)) := by
  letI := Fintype.ofFinite ι
  rw [Ob.sumAll_eq, Ob.sumAll_eq, mapSum F hf]

private noncomputable def imageStack (s : C.Stack ι) : D.Stack ι where
  total := F.ob s.total
  part i := F.ob (s.part i)
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := onMap F (s.inc_on i)
  pr_on i := onMap F (s.pr_on i)
  pr_inc i := by
    rw [mapComp F (s.pr_on i) (s.inc_on i), s.pr_inc, F.arr_idT]
  pr_inc_ne := by
    intro i j h
    rw [mapComp F (s.pr_on i) (s.inc_on j), s.pr_inc_ne h, mapZero]
  sum_inc_pr := by
    have e := congrArg F.arr s.sum_inc_pr
    rw [mapSumAll F (f := fun i => (s.inc i).comp (s.pr i))
      (fun i => (s.inc_on i).comp (s.pr_on i)), F.arr_idT] at e
    refine Eq.trans ?_ e
    exact congrArg ((F.ob s.total).sumAll (F.ob s.total) (ι := ι))
      (funext fun i => mapComp F (s.inc_on i) (s.pr_on i))

private theorem liftApply [Fintype ι] (s : C.Stack ι) {A : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On A (s.part i)) (x : C.El) :
    s.lift A f x = ∑ i, s.inc i (f i x) := by
  unfold Stack.lift
  exact Ob.sumAll_apply (f := fun i => (s.inc i).comp (f i))
    (fun i => (s.inc_on i).comp (hf i)) x

private theorem prLift (s : C.Stack ι) {A : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, (f i).On A (s.part i)) (i : ι) (x : C.El) :
    s.pr i (s.lift A f x) = f i x := by
  classical
  letI := Fintype.ofFinite ι
  rw [liftApply s hf, map_sum, Finset.sum_eq_single i]
  · rw [s.pr_inc_apply, if_pos rfl, Ob.id_apply ((hf i).apply_mem x)]
  · intro j _ hj
    rw [s.pr_inc_apply, if_neg (Ne.symm hj)]
  · simp

private theorem stackExt (s : C.Stack ι) {x y : C.El}
    (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (h : ∀ i, s.pr i x = s.pr i y) : x = y := by
  letI := Fintype.ofFinite ι
  calc
    x = ∑ i, s.inc i (s.pr i x) := by rw [s.sum_inc_pr_apply, Ob.id_apply hx]
    _ = ∑ i, s.inc i (s.pr i y) := Finset.sum_congr rfl fun i _ => congrArg (s.inc i).run (h i)
    _ = y := by rw [s.sum_inc_pr_apply, Ob.id_apply hy]

private theorem comparisonIso (s t : C.Stack ι) (he : ∀ i, s.part i = t.part i) :
    (t.lift s.total s.pr).Iso := by
  have st (i) : (s.pr i).On s.total (t.part i) :=
    ⟨(s.pr_on i).src, (s.pr_on i).tgt.trans (he i)⟩
  have ts (i) : (t.pr i).On t.total (s.part i) :=
    ⟨(t.pr_on i).src, (t.pr_on i).tgt.trans (he i).symm⟩
  constructor
  · apply Arr.mono_iff.mpr
    intro x hx ex
    apply stackExt s hx (Cut.zero_mem _)
    intro i
    rw [← prLift t st i x, ex, map_zero, map_zero]
  · apply Arr.epi_iff.mpr
    intro y hy
    refine ⟨s.lift t.total t.pr y, (s.lift t.total t.pr).apply_mem y, ?_⟩
    apply stackExt t ((t.lift s.total s.pr).apply_mem _) hy
    intro i
    rw [prLift t st, prLift s ts]

private theorem mapLift (s : C.Stack ι) (t : D.Stack ι) (he : ∀ i, F.ob (s.part i) = t.part i)
    {A : C.Ob} {f : ι → C.Arr} (hf : ∀ i, (f i).On A (s.part i)) :
    ∃ k : D.Arr, k.Iso ∧ (F.arr (s.lift A f)).tgt = k.src ∧
      t.lift (F.ob A) (fun i => F.arr (f i)) = k.comp (F.arr (s.lift A f)) := by
  let u := imageStack F s
  let k := t.lift u.total u.pr
  have hp (i) : (u.pr i).On u.total (t.part i) :=
    ⟨(u.pr_on i).src, (u.pr_on i).tgt.trans (he i)⟩
  have hu (i) : (F.arr (f i)).On (F.ob A) (u.part i) := onMap F (hf i)
  have ht (i) : (F.arr (f i)).On (F.ob A) (t.part i) :=
    ⟨(hu i).src, (hu i).tgt.trans (he i)⟩
  refine ⟨k, comparisonIso u t he, F.tgt_arr _, ?_⟩
  have e : F.arr (s.lift A f) = u.lift (F.ob A) (fun i => F.arr (f i)) := by
    unfold Stack.lift
    rw [mapSumAll F (f := fun i => (s.inc i).comp (f i))
      (fun i => (s.inc_on i).comp (hf i))]
    change _ = (F.ob A).sumAll (F.ob s.total) (fun i => (F.arr (s.inc i)).comp (F.arr (f i)))
    exact congrArg ((F.ob A).sumAll (F.ob s.total) (ι := ι))
      (funext fun i => (mapComp F (s.inc_on i) (hf i)).symm)
  rw [e]
  refine Arr.ext rfl rfl ?_
  intro x
  refine stackExt t ((t.lift (F.ob A) (fun i => F.arr (f i))).apply_mem x)
    (k.apply_mem (u.lift (F.ob A) (fun i => F.arr (f i)) x)) ?_
  intro i
  exact (prLift t ht i x).trans
    ((prLift t hp i (u.lift (F.ob A) (fun j => F.arr (f j)) x)).trans
      (prLift u hu i x)).symm

private theorem radial {X : C.Radial} {P : GoodSet} (h : X.RadialLaws P) :
    (F.table X).RadialLaws P := by
  refine ⟨fun e => onMap F (h.valid e), ?_, ?_, ?_, ?_⟩
  · intro p u v bad
    exact (congrArg F.arr (h.rad_zero bad)).trans (mapZero F _ _)
  · intro p hp u
    exact (congrArg F.arr (h.rad_self hp u)).trans (F.arr_idT _)
  · intro p u v w hu hv
    exact (mapComp F (h.valid.rad p v w) (h.valid.rad p u v)).trans
      (congrArg F.arr (h.rad_comp p hu hv))
  · intro p q u v v' w e
    exact (mapComp F (h.valid.rad q v w) (h.valid.rad p u v)).trans
      ((congrArg F.arr (h.rad_comm p q e)).trans
        (mapComp F (h.valid.rad p v' w) (h.valid.rad q u v')).symm)

private theorem hom {X Z : C.Radial} {f : ℝ → C.Arr} (hx : X.Valid) (hz : Z.Valid)
    (h : X.IsHom Z f) : (F.table X).IsHom (F.table Z) (fun w => F.arr (f w)) := by
  refine ⟨fun i => onMap F (h.on i), ?_⟩
  intro e
  exact (mapComp F (h.on _) (hx e)).trans
    ((congrArg F.arr (h.comm e)).trans (mapComp F (hz e) (h.on _)).symm)

private theorem laws {Y : C.RF} {P : GoodSet} (h : Y.RFLaws P) :
    (F.table Y).RFLaws P := by
  refine ⟨radial F h.tape_laws, fun B => radial F (h.slot_laws B),
    fun B => hom F h.tape_laws.valid (h.slot_laws B).valid (h.eval_hom B),
    fun B A => hom F (h.slot_laws B).valid (h.slot_laws A).valid (h.res_hom B A),
    ?_, ?_, ?_, ?_⟩
  · intro B A bad w
    exact (congrArg F.arr (h.res_zero bad w)).trans (mapZero F _ _)
  · intro B w
    exact (congrArg F.arr (h.res_self B w)).trans (F.arr_idT _)
  · intro B A E ha he w
    exact (mapComp F (h.valid.res A E w) (h.valid.res B A w)).trans
      (congrArg F.arr (h.res_comp ha he w))
  · intro B A ha w
    exact (mapComp F (h.valid.res B A w) (h.valid.eval B w)).trans
      (congrArg F.arr (h.res_eval ha w))

variable {W V : Coh} [W.Here] [V.Here] {φ : W.C.Map V.C} [φ.Total]
    {z : ℝ} (H : Coh.PreservesRF φ z) {P : GoodSet}

include H

private theorem tape {X : W.C.Radial} (h : X.IsTape P) : (φ.table X).IsTape P := by
  refine ⟨radial φ h.toRadialLaws, fun w => H.neutral (h.neutral w), ?_, ?_⟩
  · intro w
    change V.r (φ.ob (X.obj w)) = (φ.table X).mult * max w 0
    rw [H.r, h.rank, H.mult, mul_right_comm]
  · intro p q hp hq ne u v hu hv
    exact mapCopair φ ((h.valid.rad p u (u + v)).tgt.trans
      (h.valid.rad q v (u + v)).tgt.symm) (h.two hp hq ne hu hv)

private theorem localMap {p : Nat.Primes} {f : W.C.Arr}
    (h : (W.place p).LocalIso f) : (V.place p).LocalIso (φ.arr f) := by
  intro d hd
  rw [← H.redArr p d f]
  exact mapIso φ (h d hd)

private theorem jointMap {Y : W.C.RF} (h : Y.Valid) {p : Nat.Primes}
    (A : ι → Box) (w : ℝ) (hj : (W.place p).LocalIso (Y.joint A w)) :
    (V.place p).LocalIso ((φ.table Y).joint A w) := by
  obtain ⟨k, hk, mid, eq⟩ := mapLift φ (Y.slots A w) ((φ.table Y).slots A w)
    (fun _ => rfl) (A := Y.T w) (f := fun i => Y.eval (A i) w) (fun i => h.eval (A i) w)
  change (φ.table Y).joint A w = k.comp (φ.arr (Y.joint A w)) at eq
  change (φ.arr (Y.joint A w)).tgt = k.src at mid
  rw [eq]
  intro d hd
  let X := (V.place p).tape d
  let f := φ.arr (Y.joint A w)
  let t := (inferInstance : V.C.Tensor)
  have hi : (X.id * f).Iso := localMap H (p := p) hj d hd
  change (X.id * (k.comp f)).Iso
  have e : X.id * (k.comp f) = (X.id * k).comp (X.id * f) := by
    rw [← t.comp_mul_comp (f := X.id) (g := X.id) (h := k) (k := f) rfl mid,
      Arr.comp_id (f := X.id) (X := X) rfl]
  rw [e]
  apply (tensorIso X hk).comp hi
  rw [t.tgt_mul, t.src_mul]
  exact congrArg (fun B => X * B) mid

end RfSharpTransport

open RfSharpTransport

theorem Conjectures.Bsd.ClosureP15RfSharpV2 : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [W.Here] [V.Here]
    {F : W.C.Map V.C} [F.Total] {z : ℝ} (H : Conjectures.Bsd.SeedC03.Coh.PreservesRF F z)
    {P : Conjectures.Bsd.SeedC04.GoodSet} {Y : W.C.RF} (h : Y.SharpRF P), (F.table Y).SharpRF P) := by
  intro W V _ _ F _ z H P Y h
  have b := h.toPeriodRF.toBaseRF
  refine ⟨⟨⟨laws F b.toRFLaws, RfSharpTransport.tape H b.tape,
    fun B w => H.bundle (b.bundle_S B w), ?_, ?_⟩, ?_⟩, ?_⟩
  · intro B w
    rw [Table.S_table, H.r, b.rank_S, H.rho, mul_right_comm]
  · intro p hp u ι _ A part
    exact jointMap H b.toRFLaws.valid (p := p) A _ (b.period hp part)
  · intro B p q hp hq ne u v hu
    exact localMap H (p := p) (f := (Y.slot B).rad q u v) (h.other B hp hq ne hu)
  · intro B p hp u v hu
    exact H.sharp (p := p) (h.sharp B hp hu)
