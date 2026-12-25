import Conjectures.Bsd.ClosureExportRadcomC06Faithful

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04
open Filter

namespace Conjectures.Bsd.RfMove

section Maps
variable {C D : Sheet} (M : C.Map D) [M.Total]

private theorem dom (X : C.Ob) : M.Dom X := Map.Total.all X

omit [M.Total] in
private theorem onMap {f : C.Arr} {A B : C.Ob} (h : f.On A B) :
    (M.arr f).On (M.ob A) (M.ob B) :=
  ⟨(M.src_arr f).trans (congrArg M.ob h.src), (M.tgt_arr f).trans (congrArg M.ob h.tgt)⟩

private theorem mapId (A : C.Ob) : M.arr A.id = (M.ob A).id :=
  M.arr_id' A (dom M A)

private theorem mapComp {f g : C.Arr} (h : f.tgt = g.src) :
    M.arr (g.comp f) = (M.arr g).comp (M.arr f) :=
  M.arr_comp' g f h (dom M _) (dom M _) (dom M _)

private theorem mapAdd {f g : C.Arr} (h : f.Par g) :
    M.arr (f + g) = M.arr f + M.arr g :=
  M.arr_add' f g h (dom M _) (dom M _)

variable [M.PP]

omit [M.Total] in
private theorem botMap : M.cut ⊥ = ⊥ := Map.PP.bot (F := M)

private theorem fullMap (X : C.Ob) : M.cut X.full = (M.ob X).full :=
  Map.PP.full X (dom M X)

omit [M.Total] in
private theorem monoCut : Monotone M.cut := by
  intro U T h
  exact sup_eq_right.mp ((Map.PP.sup (F := M) U T).symm.trans
    (congrArg M.cut (sup_eq_right.mpr h)))

private theorem cutMap (f : C.Arr) {U : C.Cut} (h : U ≤ f.src.full) :
    M.cut (f.map U) = (M.arr f).map (M.cut U) :=
  Map.PP.map f U (dom M _) (dom M _) h

private theorem cutComap (f : C.Arr) {U : C.Cut} (h : U ≤ f.tgt.full) :
    M.cut (f.comap U) = (M.arr f).comap (M.cut U) :=
  Map.PP.comap f U (dom M _) (dom M _) h

private theorem imMap (f : C.Arr) : M.cut f.im = (M.arr f).im := by
  unfold Arr.im
  rw [cutMap M f le_rfl, fullMap, M.src_arr]

private theorem kerMap (f : C.Arr) : M.cut f.ker = (M.arr f).ker := by
  unfold Arr.ker
  rw [cutComap M f bot_le, botMap]

private theorem zeroMap (A B : C.Ob) : M.arr (A.zero B) = (M.ob A).zero (M.ob B) := by
  apply (Arr.eq_zero_iff_im (onMap M (Arr.on_self (A.zero B)))).mpr
  rw [← imMap, Ob.im_zero, botMap]

private theorem subIm {f g : C.Arr} (p : f.Par g) (h : M.arr f = M.arr g) :
    M.cut (f - g).im = ⊥ := by
  have e : M.arr (f - g) = M.arr (g.src.zero g.tgt) := by
    change M.arr (f + -g) = _
    rw [mapAdd M (show f.Par (-g) from p), h,
      ← mapAdd M (show g.Par (-g) from Arr.Par.refl g), Arr.add_neg_arr]
  rw [imMap, e, ← imMap, Ob.im_zero, botMap]

private theorem eqOfSub {f g : C.Arr} (p : f.Par g) (h : (f - g).im = ⊥) : f = g := by
  have e := (Arr.eq_zero_iff_im (Arr.on_self (f - g))).mpr h
  refine Arr.ext p.src p.tgt fun x => sub_eq_zero.mp ?_
  rw [← Arr.sub_apply p, e, Ob.zero_apply]

private def Detect (N : C.Map D) [N.PP] : Prop :=
  ∀ ⦃X : C.Ob⦄ ⦃U : C.Cut⦄, U ≤ X.full → N.cut U = ⊥ → U = ⊥

private theorem detectOf [C.Reg] (h : ∀ A, (M.ob A).full = ⊥ → A.full = ⊥) :
    Detect M := by
  intro X U hu e
  let i := X.incl U
  have hi : i.im = U := Ob.im_incl hu
  have hm : (M.arr i).ker = ⊥ := by
    rw [← kerMap, show i.ker = ⊥ from X.mono_incl U, botMap]
  have hz : M.arr i = (M.arr i).src.zero (M.arr i).tgt := by
    apply (Arr.eq_zero_iff_im (Arr.on_self _)).mpr
    rw [← imMap, hi, e]
  have hs : (M.ob i.src).full = ⊥ := by
    rw [← M.src_arr, ← Ob.ker_zero _ (M.arr i).tgt, ← hz, hm]
  rw [← hi, Arr.im, h i.src hs, Arr.map_bot]

private theorem arrIff (d : Detect M) {f g : C.Arr} (p : f.Par g) :
    f = g ↔ M.arr f = M.arr g :=
  ⟨congrArg M.arr, fun h => eqOfSub p (d (f - g).im_le_full (subIm M p h))⟩

private theorem cutIff [C.Coker] (d : Detect M) {A : C.Ob} {U T : C.Cut}
    (hu : U ≤ A.full) (ht : T ≤ A.full) : U ≤ T ↔ M.cut U ≤ M.cut T := by
  refine ⟨fun h => monoCut M h, fun h => ?_⟩
  let p := A.proj T
  have hk : p.ker = T := Ob.ker_proj ht
  have hs : U ≤ p.src.full := by rw [show p.src = A from A.src_proj T]; exact hu
  have hs' : M.cut U ≤ (M.arr p).src.full := by
    rw [M.src_arr, ← fullMap]
    exact monoCut M hs
  rw [← hk, ← Arr.map_eq_bot_iff hs]
  apply d (p.map_le_full U)
  rw [cutMap M p hs, Arr.map_eq_bot_iff hs', ← kerMap, hk]
  exact h

private theorem isoIff [C.Coker] (d : Detect M) (f : C.Arr) :
    f.Iso ↔ (M.arr f).Iso := by
  unfold Arr.Iso Arr.Mono Arr.Epi
  rw [← kerMap, ← imMap, M.tgt_arr, ← fullMap]
  constructor
  · rintro ⟨h, k⟩
    exact ⟨(congrArg M.cut h).trans (botMap M), congrArg M.cut k⟩
  · rintro ⟨h, k⟩
    exact ⟨d f.ker_le_full h, le_antisymm f.im_le_full
      ((cutIff M d le_rfl f.im_le_full).mpr k.ge)⟩

private theorem zeroIff (d : Detect M) {f : C.Arr} {A B : C.Ob} (h : f.On A B) :
    f = A.zero B ↔ M.arr f = (M.ob A).zero (M.ob B) := by
  rw [← zeroMap]
  exact arrIff M d (show f.Par (A.zero B) from h)

private theorem idIff (d : Detect M) {f : C.Arr} {A : C.Ob} (h : f.On A A) :
    f = A.id ↔ M.arr f = (M.ob A).id := by
  rw [← mapId]
  exact arrIff M d (show f.Par A.id from h)

private theorem compIff (d : Detect M) {f g k : C.Arr} {A B E : C.Ob}
    (hg : g.On B E) (hf : f.On A B) (hk : k.On A E) :
    g.comp f = k ↔ (M.arr g).comp (M.arr f) = M.arr k := by
  rw [← mapComp M (hf.tgt.trans hg.src.symm)]
  exact arrIff M d ((hg.comp hf).par hk)

private theorem squareIff (d : Detect M) {f g a b : C.Arr} {A B E L : C.Ob}
    (hg : g.On B E) (hf : f.On A B) (hb : b.On L E) (ha : a.On A L) :
    g.comp f = b.comp a ↔ (M.arr g).comp (M.arr f) = (M.arr b).comp (M.arr a) := by
  rw [← mapComp M (hf.tgt.trans hg.src.symm), ← mapComp M (ha.tgt.trans hb.src.symm)]
  exact arrIff M d ((hg.comp hf).par (hb.comp ha))

end Maps

section Additive
variable {C D : Sheet} (M : C.Map D) [M.Total] [M.StrictAdd]

private theorem fstMap (A B : C.Ob) : M.arr (A.fst B) = (M.ob A).fst (M.ob B) :=
  Map.StrictAdd.fst A B (dom M _) (dom M _)

private theorem sndMap (A B : C.Ob) : M.arr (A.snd B) = (M.ob A).snd (M.ob B) :=
  Map.StrictAdd.snd A B (dom M _) (dom M _)

private theorem plusMap (A B : C.Ob) : M.ob (A.plus B) = (M.ob A).plus (M.ob B) :=
  (M.src_arr (A.fst B)).symm.trans (congrArg Arr.src (fstMap M A B))

private theorem copairMap {f g : C.Arr} (e : f.tgt = g.tgt) :
    M.arr (f.copair g) = (M.arr f).copair (M.arr g) := by
  have p : (f.comp (f.src.fst g.src)).Par (g.comp (f.src.snd g.src)) := ⟨rfl, e⟩
  unfold Arr.copair
  rw [mapAdd M p, mapComp M (show (f.src.fst g.src).tgt = f.src from rfl),
    mapComp M (show (f.src.snd g.src).tgt = g.src from rfl), fstMap, sndMap,
    M.src_arr, M.src_arr]

private theorem finMap {n : ℕ} (X : Fin n → C.Ob) :
    M.ob (Stack.fin X).total = (Stack.fin (fun i => M.ob (X i))).total ∧
    ∀ i, M.arr ((Stack.fin X).pr i) = (Stack.fin (fun j => M.ob (X j))).pr i := by
  induction n with
  | zero => exact ⟨Map.StrictAdd.zero (F := M), fun i => Fin.elim0 i⟩
  | succ n ih =>
    let s := Stack.fin (fun i : Fin n => X i.succ)
    let t := Stack.fin (fun i : Fin n => M.ob (X i.succ))
    have e : M.ob s.total = t.total := (ih (fun i => X i.succ)).1
    have ep : ∀ i, M.arr (s.pr i) = t.pr i := (ih (fun i => X i.succ)).2
    constructor
    · change M.ob ((X 0).plus s.total) = (M.ob (X 0)).plus t.total
      rw [plusMap, e]
    · intro i
      cases i using Fin.cases with
      | zero =>
        change M.arr ((X 0).fst s.total) = (M.ob (X 0)).fst t.total
        rw [fstMap, e]
      | succ j =>
        change M.arr ((s.pr j).comp ((X 0).snd s.total)) =
          (t.pr j).comp ((M.ob (X 0)).snd t.total)
        have mid : ((X 0).snd s.total).tgt = (s.pr j).src := (s.pr_on j).src.symm
        rw [mapComp M mid, ep, sndMap, e]

private theorem prLift {ι : Type} [Finite ι] (s : C.Stack ι) {A : C.Ob} {f : ι → C.Arr}
    (h : ∀ i, (f i).On A (s.part i)) (i : ι) :
    (s.pr i).comp (s.lift A f) = f i := by
  classical
  let _ := Fintype.ofFinite ι
  refine Arr.ext (h i).src.symm ((s.pr_on i).tgt.trans (h i).tgt.symm) fun x => ?_
  have eq : s.lift A f x = ∑ j, s.inc j (f j x) :=
    Ob.sumAll_apply (X := A) (Y := s.total) (f := fun j => (s.inc j).comp (f j))
      (fun j => (s.inc_on j).comp (h j)) x
  rw [Arr.comp_apply, eq, map_sum (s.pr i).run]
  rw [Finset.sum_eq_single i]
  · rw [s.pr_inc_apply i i, if_pos rfl]
    exact Ob.id_apply ((h i).apply_mem x)
  · intro j _ hji
    rw [s.pr_inc_apply i j, if_neg (Ne.symm hji)]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem liftMap {ι : Type} [Finite ι] (X : ι → C.Ob) (A : C.Ob) (f : ι → C.Arr)
    (h : ∀ i, (f i).On A (X i)) :
    M.arr ((stack X).lift A f) = (stack (fun i => M.ob (X i))).lift (M.ob A)
      (fun i => M.arr (f i)) := by
  let _ := Fintype.ofFinite ι
  let s := stack X
  let t := stack (fun i => M.ob (X i))
  let a := M.arr (s.lift A f)
  let b := t.lift (M.ob A) (fun i => M.arr (f i))
  let e := Finite.equivFin ι
  have ht : M.ob s.total = t.total := (finMap M (fun i => X (e.symm i))).1
  have hp (i : ι) : M.arr (s.pr i) = t.pr i :=
    (finMap M (fun j => X (e.symm j))).2 (e i)
  have ha : a.On (M.ob A) t.total :=
    ⟨M.src_arr (s.lift A f), (M.tgt_arr (s.lift A f)).trans ht⟩
  have hb : b.On (M.ob A) t.total := ⟨rfl, rfl⟩
  have comm (i : ι) : (t.pr i).comp a = (t.pr i).comp b := by
    have mid : (s.lift A f).tgt = (s.pr i).src := (s.pr_on i).src.symm
    calc
      (t.pr i).comp a = (M.arr (s.pr i)).comp (M.arr (s.lift A f)) :=
        congrArg (fun g : D.Arr => g.comp a) (hp i).symm
      _ = M.arr ((s.pr i).comp (s.lift A f)) := (mapComp M mid).symm
      _ = M.arr (f i) := congrArg M.arr (prLift s (A := A) (f := f) h i)
      _ = (t.pr i).comp b :=
        (prLift t (A := M.ob A) (f := fun j => M.arr (f j))
          (fun j => onMap M (h j)) i).symm
  refine Arr.ext (ha.src.trans hb.src.symm) (ha.tgt.trans hb.tgt.symm) fun x => ?_
  calc
    a x = ∑ i, t.inc i (t.pr i (a x)) :=
      (Ob.id_apply (ha.apply_mem x)).symm.trans (t.sum_inc_pr_apply _).symm
    _ = ∑ i, t.inc i (t.pr i (b x)) :=
      Finset.sum_congr rfl fun i _ => congrArg (t.inc i).run (Arr.congr_apply (comm i) x)
    _ = b x := (t.sum_inc_pr_apply _).trans (Ob.id_apply (hb.apply_mem x))

end Additive

section TensorMaps
variable {C D : Sheet} (M : C.Map D) [M.Total]
variable [C.Tensor] [D.Tensor] [M.Sym] [M.StrictMul]

omit [M.Total] in
private theorem oneMap : M.ob 1 = 1 := by
  have h : M.unit = 1 := Map.StrictMul.unit_one (F := M)
  rw [← (inferInstance : D.Tensor).id_one] at h
  exact M.splits.unit_on.src.symm.trans (congrArg Arr.src h)

private theorem mulMap (f g : C.Arr) : M.arr (f * g) = M.arr f * M.arr g := by
  have h := Map.Sym.natural (F := M) f g (dom M _) (dom M _) (dom M _) (dom M _)
  have sp (X Y : C.Ob) : M.split X Y = (M.ob X * M.ob Y).id :=
    Map.StrictMul.split_id X Y (dom M _) (dom M _)
  have src : (M.arr f * M.arr g).src = M.ob f.src * M.ob g.src := by
    rw [Tensor.src_mul, M.src_arr, M.src_arr]
  have tgt : (M.arr (f * g)).tgt = M.ob f.tgt * M.ob g.tgt := by
    rw [M.tgt_arr, Tensor.tgt_mul]
    exact (M.splits.split_on f.tgt g.tgt).src.symm.trans (congrArg Arr.src (sp f.tgt g.tgt))
  change (M.arr f * M.arr g).comp (M.split f.src g.src) =
    (M.split f.tgt g.tgt).comp (M.arr (f * g)) at h
  rw [sp f.src g.src, sp f.tgt g.tgt, Arr.comp_id src, Arr.id_comp tgt] at h
  exact h.symm

end TensorMaps

section Systems
variable {W V : Coh} [W.Here] [V.Here] (F : W.Strong V)

private theorem rankMap (A : W.C.Ob) : V.r (F.c.ob A) = W.r A := by
  unfold Coh.r
  rw [F.eta_ob, F.rk]

private theorem detectG : Detect F.g := by
  apply detectOf
  intro A h
  exact Ob.rk_eq_zero.mp ((F.rk A).symm.trans (Ob.rk_eq_zero.mpr h))

private theorem detectC : Detect F.c := by
  apply detectOf
  intro A h
  have tor : W.Tor A := by
    change W.r A = 0
    rw [← rankMap F A]
    change (V.η.ob (F.c.ob A)).rk = 0
    apply Ob.rk_eq_zero.mpr
    rw [← fullMap V.η (F.c.ob A), h, botMap V.η]
  have hd : W.d A = 0 := by
    rw [← F.d A]
    change V.charge (F.c.ob A).full = 0
    rw [h, V.charge.zero]
  by_contra hne
  exact (W.tor_pos tor hne).ne' hd

private theorem bundleIff (A : W.C.Ob) : W.Bundle A ↔ V.Bundle (F.c.ob A) := by
  refine ⟨fun b => F.bundle b, fun h => (W.bundle_iff A).mpr ?_⟩
  intro U hu hz
  have hu' : F.c.cut U ≤ (F.c.ob A).full :=
    (monoCut F.c hu).trans (fullMap F.c A).le
  apply detectC F (X := A) (U := U) hu
  apply (V.bundle_iff (F.c.ob A)).mp h hu'
  have e : (A.incl U).im = U := Ob.im_incl hu
  calc
    V.η.cut (F.c.cut U) = (V.η.arr (F.c.arr (A.incl U))).im := by
      rw [← imMap V.η, ← imMap F.c, e]
    _ = F.g.cut (W.η.cut U) := by
      rw [F.eta_arr, ← imMap F.g, ← imMap W.η, e]
    _ = ⊥ := by rw [hz, botMap F.g]

private theorem neutralTest {A : W.C.Ob} (b : W.Bundle A) :
    W.Neutral A ↔ W.d A = 0 ∧ (W.D A).H 0 ≤ 0 := by
  have formula : (W.D A).H 0 = sSup (W.deg A '' {X | W.Reg A X}) := by
    have score : (W.D A).score 0 = W.deg A := by
      funext X
      change W.deg A X - 0 * len X = W.deg A X
      rw [zero_mul, sub_zero]
    unfold Deg.H
    rw [score] <;> rfl
  rw [formula, Coh.neutral_iff]
  constructor
  · rintro ⟨_, e, h⟩
    refine ⟨e, Real.sSup_nonpos ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  · rintro ⟨e, h⟩
    obtain ⟨c, hc⟩ := Coh.Metric.bdd (W := W) b
    have bounded : BddAbove (W.deg A '' {X | W.Reg A X}) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hc hx
    refine ⟨b, e, fun x hx => le_trans ?_ h⟩
    exact le_csSup bounded (show W.deg A x ∈ W.deg A '' {X | W.Reg A X} from ⟨x, hx, rfl⟩)

private theorem noPens (A : W.C.Ob) (p : Pens (Fin 0) W.G.Cut) :
    (W.D A).P p 0 = (W.D A).H 0 := by
  have loss : ∀ x : W.G.Cut, p.loss x = 0 := by
    intro x
    simp [Pens.loss]
  have e : (W.D A).penalize p = W.D A := by
    unfold Deg.penalize
    simp only [loss, sub_zero] <;> rfl
  rw [Deg.P, e, neg_zero]

private theorem neutralIff (A : W.C.Ob) : W.Neutral A ↔ V.Neutral (F.c.ob A) := by
  by_cases b : W.Bundle A
  · let p : Pens (Fin 0) W.G.Cut := ⟨Fin.elim0, Fin.elim0⟩
    have e := F.P_fin b p 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    rw [noPens (W := V) (F.c.ob A) (p.map F.g.cut), noPens (W := W) A p] at e
    rw [neutralTest b, neutralTest (F.bundle b), e, F.d]
  · exact iff_of_false (fun h => b (Coh.Neutral.bundle h))
      (fun h => b ((bundleIff F A).mpr (Coh.Neutral.bundle h)))

private theorem etaLe {A B : W.C.Ob} {f : W.C.Arr} (hf : f.On A B)
    (b : W.Bundle B) {U : W.C.Cut} (hu : U ≤ A.full)
    (h : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  have hs : U ≤ f.src.full := by rw [hf.src]; exact hu
  have hs' : W.η.cut U ≤ (W.η.arr f).src.full := by
    rw [W.η.src_arr, ← fullMap]
    exact monoCut W.η hs
  apply (Arr.map_eq_bot_iff hs).mp
  apply (W.bundle_iff B).mp b
  · rw [← hf.tgt]
    exact f.map_le_full U
  · rw [cutMap W.η f hs]
    exact (Arr.map_eq_bot_iff hs').mpr h

private theorem kernelSat {A B : W.C.Ob} {f : W.C.Arr} (hf : f.On A B)
    (b : W.Bundle B) : W.sat A (W.η.arr f).ker = f.ker := by
  let p := A.proj f.ker
  have hk : f.ker ≤ A.full := hf.src ▸ f.ker_le_full
  have hp : p.ker = f.ker := Ob.ker_proj hk
  have he : (W.η.arr p).ker = (W.η.arr f).ker := by
    rw [← kerMap, hp, kerMap]
  have sat : W.Saturated A f.ker := by
    refine ⟨hk, (W.bundle_iff _).mpr ?_⟩
    intro U hu hu0
    have ht : U ≤ p.tgt.full := hu
    have le : p.comap U ≤ A.full := by
      rw [← show p.src = A from A.src_proj f.ker]
      exact p.comap_le_full U
    have sub : p.comap U ≤ f.ker := by
      apply etaLe hf b le
      rw [cutComap W.η p ht, hu0, Arr.comap_bot, he] <;> exact le_rfl
    have epi : p.Epi := A.epi_proj _
    apply le_bot_iff.mp
    calc
      U = p.map (p.comap U) := (epi.map_comap ht).symm
      _ ≤ p.map p.ker := p.map_mono (sub.trans hp.ge)
      _ = ⊥ := p.map_ker
  have ex : ∃ T, W.Saturated A T ∧ W.η.cut T = (W.η.arr f).ker :=
    ⟨f.ker, sat, kerMap W.η f⟩
  have spec : W.Saturated A (W.sat A (W.η.arr f).ker) ∧
      W.η.cut (W.sat A (W.η.arr f).ker) = (W.η.arr f).ker :=
    Classical.epsilon_spec ex
  refine le_antisymm (etaLe hf b spec.1.le spec.2.le) ?_
  let T := W.sat A (W.η.arr f).ker
  have eq : (A.proj T).ker = T := Ob.ker_proj spec.1.le
  have sub : W.η.cut f.ker ≤ (W.η.arr (A.proj T)).ker := by
    rw [← kerMap W.η (A.proj T), eq, kerMap W.η f]
    exact spec.2.ge
  exact (etaLe (A.proj_on T) spec.1.bundle hk sub).trans eq.le

private theorem chargeMap {A : W.C.Ob} {U : W.C.Cut} (hu : U ≤ A.full) :
    V.charge (F.c.cut U) = W.charge U := by
  have inc : F.c.arr (A.incl U) = (F.c.ob A).incl (F.c.cut U) :=
    Map.StrictSub.incl (F := F.c) A U (dom F.c _) (dom F.c _) hu
  have sub : F.c.ob (A.sub U) = (F.c.ob A).sub (F.c.cut U) :=
    (F.c.src_arr (A.incl U)).symm.trans (congrArg Arr.src inc)
  have hv : F.c.cut U ≤ (F.c.ob A).full := by
    rw [← fullMap]
    exact monoCut F.c hu
  rw [← V.charge.obj_sub (F.c.ob A) (F.c.cut U) hv, ← sub, ← W.charge.obj_sub A U hu]
  exact F.d (A.sub U)

private theorem evalDegree {A B : W.C.Ob} {f : W.C.Arr} (hf : f.On A B) (b : W.Bundle B) :
    V.deg (F.c.ob A) (V.η.arr (F.c.arr f)).ker = W.deg A (W.η.arr f).ker := by
  unfold Coh.deg
  rw [kernelSat (onMap F.c hf) (F.bundle b), kernelSat hf b, ← kerMap]
  exact chargeMap F (A := A) (U := f.ker) (hf.src ▸ f.ker_le_full)

private theorem inclSpec {A B : W.C.Ob} (h : W.Below A B) :
    (W.incl A B).On A B ∧ W.η.arr (W.incl A B) = (W.η.ob A).id := by
  unfold Coh.incl Coh.lift
  rw [dif_pos h.toIntegral]
  exact h.lift.choose_spec

private theorem inclMap {A B : W.C.Ob} (h : W.Below A B)
    (k : V.Below (F.c.ob A) (F.c.ob B)) :
    F.c.arr (W.incl A B) = V.incl (F.c.ob A) (F.c.ob B) := by
  have p := (onMap F.c (inclSpec h).1).par (inclSpec k).1
  have e : V.η.arr (F.c.arr (W.incl A B)) = V.η.arr (V.incl (F.c.ob A) (F.c.ob B)) := by
    rw [F.eta_arr, (inclSpec h).2, mapId, (inclSpec k).2, F.eta_ob]
  apply eqOfSub p
  apply (V.bundle_iff _).mp k.right
  · let f := F.c.arr (W.incl A B) - V.incl (F.c.ob A) (F.c.ob B)
    have ht : f.tgt = F.c.ob B := (onMap F.c (inclSpec h).1).tgt
    exact f.im_le_full.trans (congrArg Ob.full ht).le
  · exact subIm V.η p e

variable [F.toMap.Here]

private theorem lineIncl (r : RP) {d : ℝ} (hd : 0 ≤ d) :
    F.c.arr (W.incl ((W.place r).line (-d)) 1) = V.incl ((V.place r).line (-d)) 1 := by
  have below (Z : Coh) [Z.Here] : Z.Below ((Z.place r).line (-d)) 1 := by
    have h := (Z.place r).mono (neg_nonpos.mpr hd)
    rw [(Z.place r).zero] at h
    exact h
  have eq := (F.toMap.place r).line (-d)
  have k : V.Below (F.c.ob ((W.place r).line (-d))) (F.c.ob 1) := by
    rw [eq, oneMap]
    exact below V
  rw [inclMap F (below W) k, eq, oneMap]

private theorem tapeMap (r : RP) {d : ℝ} (hd : 0 ≤ d) :
    F.c.ob ((W.place r).tape d) = (V.place r).tape d := by
  let i := W.incl ((W.place r).line (-d)) 1
  have ht : i.tgt = 1 := by
    have h := (W.place r).mono (neg_nonpos.mpr hd)
    rw [(W.place r).zero] at h
    exact (inclSpec h).1.tgt
  have hi : i.im ≤ (1 : W.C.Ob).full := ht ▸ i.im_le_full
  have ep : F.c.arr ((1 : W.C.Ob).proj i.im) = (F.c.ob 1).proj (F.c.cut i.im) :=
    Map.StrictQuot.proj (F := F.c) 1 i.im (dom F.c _) (dom F.c _) hi
  change F.c.ob ((1 : W.C.Ob).proj i.im).tgt =
    ((1 : V.C.Ob).proj (V.incl ((V.place r).line (-d)) 1).im).tgt
  have ei : F.c.arr i = V.incl ((V.place r).line (-d)) 1 := lineIncl F r hd
  rw [← F.c.tgt_arr, ep, oneMap F.c, imMap F.c i, ei]

private theorem redMap (r : RP) {d : ℝ} (hd : 0 ≤ d) (f : W.C.Arr) :
    F.c.arr ((W.place r).redArr d f) = (V.place r).redArr d (F.c.arr f) := by
  unfold Coh.Place.redArr
  rw [mulMap, mapId, tapeMap F r hd]

private theorem localIff (r : RP) (f : W.C.Arr) :
    (W.place r).LocalIso f ↔ (V.place r).LocalIso (F.c.arr f) := by
  unfold Coh.Place.LocalIso
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  rw [← redMap F r hd]
  exact isoIff F.c (detectC F) _

private theorem powerMap (r : RP) {d : ℝ} (hd : 0 ≤ d) (B : W.C.Ob) :
    F.c.cut ((W.place r).power d B) = (V.place r).power d (F.c.ob B) := by
  unfold Coh.Place.power Coh.Place.incoming
  rw [imMap, mulMap, mapId, lineIncl F r hd]

private theorem powerLe (r : RP) {d : ℝ} (hd : 0 ≤ d) (B : W.C.Ob) :
    (W.place r).power d B ≤ B.full := by
  have h := (W.place r).mono (neg_nonpos.mpr hd)
  rw [(W.place r).zero] at h
  have ht : ((W.place r).incoming d B).tgt = B := by
    unfold Coh.Place.incoming
    rw [Tensor.tgt_mul, (inclSpec h).1.tgt, Ob.tgt_id, one_mul]
  exact ((W.place r).incoming d B).im_le_full.trans (congrArg Ob.full ht).le

private theorem sharpIff (r : RP) {A B : W.C.Ob} {f : W.C.Arr} (hf : f.On A B)
    (l u : ℝ) : (W.place r).Sharp A B f l u ↔
      (V.place r).Sharp (F.c.ob A) (F.c.ob B) (F.c.arr f) l u := by
  have hi : f.im ≤ B.full := hf.tgt ▸ f.im_le_full
  have gen : (W.η.arr f).Iso ↔ (V.η.arr (F.c.arr f)).Iso := by
    rw [F.eta_arr]
    exact isoIff F.g (detectG F) _
  have lower (hl : 0 ≤ l) : f.im ≤ (W.place r).power l B ↔
      (F.c.arr f).im ≤ (V.place r).power l (F.c.ob B) := by
    rw [← imMap F.c f, ← powerMap F r hl]
    exact cutIff F.c (detectC F) hi (powerLe (W := W) r hl B)
  have upper (hu : 0 ≤ u) : (W.place r).power u B ≤ f.im ↔
      (V.place r).power u (F.c.ob B) ≤ (F.c.arr f).im := by
    rw [← imMap F.c f, ← powerMap F r hu]
    exact cutIff F.c (detectC F) (powerLe (W := W) r hu B) hi
  constructor
  · intro h
    exact ⟨⟨F.bundle h.source, F.bundle h.target, onMap F.c hf, gen.mp h.generic⟩,
      h.nonneg, h.le, (lower h.nonneg).mp h.lower, (upper h.hi_nonneg).mp h.upper⟩
  · intro h
    exact ⟨⟨(bundleIff F A).mpr h.source, (bundleIff F B).mpr h.target, hf, gen.mpr h.generic⟩,
      h.nonneg, h.le, (lower h.nonneg).mpr h.lower, (upper h.hi_nonneg).mpr h.upper⟩

private theorem crossingIff (r : RP) {d : ℝ} (hd : 0 ≤ d) {f g : W.C.Arr}
    (e : f.src = g.src) :
    ((W.place r).redArr d f).ker ≤ ((W.place r).redArr d g).ker ↔
    ((V.place r).redArr d (F.c.arr f)).ker ≤ ((V.place r).redArr d (F.c.arr g)).ker := by
  have mid : ((W.place r).redArr d f).src = ((W.place r).redArr d g).src := by
    unfold Coh.Place.redArr
    rw [Tensor.src_mul, Tensor.src_mul, e]
  rw [← redMap F r hd f, ← redMap F r hd g, ← kerMap F.c, ← kerMap F.c]
  exact cutIff F.c (detectC F) (A := ((W.place r).redArr d g).src) (mid ▸ ((W.place r).redArr d f).ker_le_full)
    ((W.place r).redArr d g).ker_le_full

end Systems

section Diagrams
variable {W V : Coh} [W.Here] [V.Here] (F : W.Strong V)
variable {P : GoodSet}

private theorem radialIff {X : W.C.Radial} (v : X.Valid) :
    X.RadialLaws P ↔ (F.c.table X).RadialLaws P := by
  have d := detectC F
  have z (p : Nat.Primes) (u w : ℝ) := zeroIff F.c d (v.rad p u w)
  have i (p : Nat.Primes) (u : ℝ) := idIff F.c d (v.rad p u u)
  have c (p : Nat.Primes) (u t w : ℝ) :=
    compIff F.c d (v.rad p t w) (v.rad p u t) (v.rad p u w)
  have s (p q : Nat.Primes) (u t t' w : ℝ) :=
    squareIff F.c d (v.rad q t w) (v.rad p u t) (v.rad p t' w) (v.rad q u t')
  constructor
  · intro h
    refine ⟨fun e => onMap F.c (v e), ?_, ?_, ?_, ?_⟩
    · intro p u w bad
      exact (z p u w).mp (h.rad_zero bad)
    · intro p hp u
      exact (i p u).mp (h.rad_self hp u)
    · intro p u t w a b
      exact (c p u t w).mp (h.rad_comp p a b)
    · intro p q u t t' w e
      exact (s p q u t t' w).mp (h.rad_comm p q e)
  · intro h
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · intro p u w bad
      exact (z p u w).mpr (h.rad_zero bad)
    · intro p hp u
      exact (i p u).mpr (h.rad_self hp u)
    · intro p u t w a b
      exact (c p u t w).mpr (h.rad_comp p a b)
    · intro p q u t t' w e
      exact (s p q u t t' w).mpr (h.rad_comm p q e)

private theorem homIff {X Y : W.C.Radial} (vx : X.Valid) (vy : Y.Valid)
    (f : ℝ → W.C.Arr) (onF : ∀ u, (f u).On (X.obj u) (Y.obj u)) :
    X.IsHom Y f ↔ (F.c.table X).IsHom (F.c.table Y) (fun u => F.c.arr (f u)) := by
  have sq (p : Nat.Primes) (u w : ℝ) :=
    squareIff F.c (detectC F) (onF w) (vx.rad p u w) (vy.rad p u w) (onF u)
  constructor
  · intro h
    exact Table.isHom_radial (X := F.c.table X) (Y := F.c.table Y)
      (m := fun u => F.c.arr (f u)) (fun u => onMap F.c (onF u))
      (fun p u w => (sq p u w).mp (h.rad p u w))
  · intro h
    exact Table.isHom_radial (X := X) (Y := Y) (m := f) onF (fun p u w => (sq p u w).mpr (h.rad p u w))

private theorem lawsIff {X : W.C.RF} (v : X.Valid) :
    X.RFLaws P ↔ (F.c.table X).RFLaws P := by
  have d := detectC F
  have ev (B : Box) := homIff F v.tape (v.slot B) (X.eval B) (v.eval B)
  have res (B A : Box) := homIff F (v.slot B) (v.slot A) (X.res B A) (v.res B A)
  have c (B A D : Box) (w : ℝ) :=
    compIff F.c d (v.res A D w) (v.res B A w) (v.res B D w)
  have a (B A : Box) (w : ℝ) :=
    compIff F.c d (v.res B A w) (v.eval B w) (v.eval A w)
  constructor
  · intro h
    refine ⟨(radialIff (P := P) F v.tape).mp h.tape_laws,
      fun B => (radialIff (P := P) F (v.slot B)).mp (h.slot_laws B),
      fun B => (ev B).mp (h.eval_hom B), fun B A => (res B A).mp (h.res_hom B A),
      ?_, ?_, ?_, ?_⟩
    · intro B A bad w
      exact (zeroIff F.c d (v.res B A w)).mp (h.res_zero bad w)
    · intro B w
      exact (idIff F.c d (v.res B B w)).mp (h.res_self B w)
    · intro B A D ha hd w
      exact (c B A D w).mp (h.res_comp ha hd w)
    · intro B A ha w
      exact (a B A w).mp (h.res_eval ha w)
  · intro h
    refine ⟨(radialIff (P := P) F v.tape).mpr h.tape_laws,
      fun B => (radialIff (P := P) F (v.slot B)).mpr (h.slot_laws B),
      fun B => (ev B).mpr (h.eval_hom B), fun B A => (res B A).mpr (h.res_hom B A),
      ?_, ?_, ?_, ?_⟩
    · intro B A bad w
      exact (zeroIff F.c d (v.res B A w)).mpr (h.res_zero bad w)
    · intro B w
      exact (idIff F.c d (v.res B B w)).mpr (h.res_self B w)
    · intro B A D ha hd w
      exact (c B A D w).mpr (h.res_comp ha hd w)
    · intro B A ha w
      exact (a B A w).mpr (h.res_eval ha w)

private theorem tapeIff {X : W.C.Radial} (v : X.Valid) :
    X.IsTape P ↔ (F.c.table X).IsTape P := by
  have rank (w : ℝ) : W.r (X.obj w) = X.mult * max w 0 ↔
      V.r ((F.c.table X).obj w) = (F.c.table X).mult * max w 0 := by
    change W.r (X.obj w) = W.r (X.obj 1) * max w 0 ↔
      V.r (F.c.ob (X.obj w)) = V.r (F.c.ob (X.obj 1)) * max w 0
    rw [rankMap F (X.obj w), rankMap F (X.obj 1)]
  have two (p q : Nat.Primes) (u w : ℝ) :
      ((X.rad p u (u+w)).copair (X.rad q w (u+w))).Iso ↔
      (((F.c.table X).rad p u (u+w)).copair ((F.c.table X).rad q w (u+w))).Iso := by
    have e := (v.rad p u (u+w)).tgt.trans (v.rad q w (u+w)).tgt.symm
    have eq := copairMap F.c (f := X.rad p u (u+w)) (g := X.rad q w (u+w)) e
    exact (isoIff F.c (detectC F) _).trans (iff_of_eq (congrArg Arr.Iso eq))
  constructor
  · intro h
    refine ⟨(radialIff (P := P) F v).mp h.toRadialLaws, fun w => (neutralIff F _).mp (h.neutral w),
      fun w => (rank w).mp (h.rank w), ?_⟩
    intro p q hp hq ne u w hu hw
    exact (two p q u w).mp (h.two hp hq ne hu hw)
  · intro h
    refine ⟨(radialIff (P := P) F v).mpr h.toRadialLaws,
      fun w => (neutralIff F (X.obj w)).mpr (h.neutral w), fun w => (rank w).mpr (h.rank w), ?_⟩
    intro p q hp hq ne u w hu hw
    exact (two p q u w).mpr (h.two hp hq ne hu hw)

variable [F.toMap.Here]
variable {X : W.C.RF}

private theorem rhoMap (Y : W.C.RF) : (F.c.table Y).ρ = Y.ρ :=
  rankMap F (Y.T 1)

private theorem jointIff (v : X.Valid) (r : RP) {ι : Type} [Finite ι] (A : ι → Box) (w : ℝ) :
    (W.place r).LocalIso (X.joint A w) ↔ (V.place r).LocalIso ((F.c.table X).joint A w) := by
  have e : F.c.arr (X.joint A w) = (F.c.table X).joint A w :=
    liftMap F.c (fun i => X.S (A i) w) (X.T w) (fun i => X.eval (A i) w)
      (fun i => v.eval (A i) w)
  rw [localIff F r, e]

private theorem baseIff (v : X.Valid) : X.BaseRF P ↔ (F.c.table X).BaseRF P := by
  have rank (B : Box) (w : ℝ) : W.r (X.S B w) = X.ρ * B.mass ↔
      V.r ((F.c.table X).S B w) = (F.c.table X).ρ * B.mass := by
    change W.r (X.S B w) = X.ρ * B.mass ↔
      V.r (F.c.ob (X.S B w)) = (F.c.table X).ρ * B.mass
    rw [rankMap F (X.S B w), rhoMap F X]
  constructor
  · intro h
    refine ⟨(lawsIff (P := P) F v).mp h.toRFLaws, (tapeIff (P := P) F v.tape).mp h.tape,
      fun B w => F.bundle (h.bundle_S B w), fun B w => (rank B w).mp (h.rank_S B w), ?_⟩
    intro p hp t ι inst A part
    exact (jointIff F v (some p) A (t * Conjectures.Bsd.SeedC07.logPrime p)).mp (h.period hp part)
  · intro h
    refine ⟨(lawsIff (P := P) F v).mpr h.toRFLaws, (tapeIff (P := P) F v.tape).mpr h.tape,
      fun B w => (bundleIff F (X.S B w)).mpr (h.bundle_S B w),
      fun B w => (rank B w).mpr (h.rank_S B w), ?_⟩
    intro p hp t ι inst A part
    exact (jointIff F v (some p) A (t * Conjectures.Bsd.SeedC07.logPrime p)).mpr (h.period hp part)

private theorem periodIff (v : X.Valid) : X.PeriodRF P ↔ (F.c.table X).PeriodRF P := by
  constructor
  · intro h
    refine ⟨(baseIff (P := P) F v).mp h.toBaseRF, ?_⟩
    intro B p q hp hq ne u w hu
    exact (localIff F (some p) ((X.slot B).rad q u w)).mp (h.other B hp hq ne hu)
  · intro h
    refine ⟨(baseIff (P := P) F v).mpr h.toBaseRF, ?_⟩
    intro B p q hp hq ne u w hu
    exact (localIff F (some p) ((X.slot B).rad q u w)).mpr (h.other B hp hq ne hu)

private theorem sharpRFIff (v : X.Valid) : X.SharpRF P ↔ (F.c.table X).SharpRF P := by
  constructor
  · intro h
    refine ⟨(periodIff (P := P) F v).mp h.toPeriodRF, ?_⟩
    intro B p hp u w hu
    exact (sharpIff F (some p) ((v.slot B).rad p u w)
      (B.lowDepth p (w - u)) (B.highDepth p (w - u))).mp (h.sharp B hp hu)
  · intro h
    refine ⟨(periodIff (P := P) F v).mpr h.toPeriodRF, ?_⟩
    intro B p hp u w hu
    exact (sharpIff F (some p) ((v.slot B).rad p u w)
      (B.lowDepth p (w - u)) (B.highDepth p (w - u))).mpr (h.sharp B hp hu)

private theorem boundIff (Y : W.C.RF) : (∃ K, Y.Bound K) ↔ ∃ K, (F.c.table Y).Bound K := by
  apply exists_congr
  intro K
  unfold Table.Bound
  apply forall_congr'
  intro B
  apply forall_congr'
  intro w
  have e : V.d ((F.c.table Y).S B w) = W.d (Y.S B w) := F.d (Y.S B w)
  rw [e, rhoMap F Y]

private theorem weakIff (v : X.Valid) : X.WeakRF P ↔ (F.c.table X).WeakRF P := by
  have cross (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (B A : Box) (w : ℝ) :=
    crossingIff F (some p) hd (f := X.eval B w) (g := X.eval A w)
      ((v.eval B w).src.trans (v.eval A w).src.symm)
  constructor
  · intro h
    refine ⟨(sharpRFIff (P := P) F v).mp h.toSharpRF, (boundIff F X).mp h.bound, ?_⟩
    intro p hp d hd B A al
    exact (h.crossing hp hd al).mono fun w hw => (cross p hd B A w).mp hw
  · intro h
    refine ⟨(sharpRFIff (P := P) F v).mpr h.toSharpRF, (boundIff F X).mpr h.bound, ?_⟩
    intro p hp d hd B A al
    exact (h.crossing hp hd al).mono fun w hw => (cross p hd B A w).mpr hw

private theorem defectMap (h : X.WeakRF P) (B : Box) :
    (F.c.table X).defect B = X.defect B := by
  funext w
  have base := h.toSharpRF.toPeriodRF.toBaseRF
  have valid : X.Valid := base.toRFLaws.valid
  change V.d (F.c.ob (X.S B w)) +
      V.deg (F.c.ob (X.T w)) (V.η.arr (F.c.arr (X.eval B w))).ker =
    W.d (X.S B w) + W.deg (X.T w) (W.η.arr (X.eval B w)).ker
  rw [F.d, evalDegree F (valid.eval B w) (base.bundle_S B w)]

private theorem rfIff (v : X.Valid) : X.IsRF P ↔ (F.c.table X).IsRF P := by
  constructor
  · intro h
    refine ⟨(weakIff (P := P) F v).mp h.toWeakRF, fun B => ?_⟩
    rw [defectMap F h.toWeakRF B]
    exact h.full B
  · intro h
    have k := (weakIff (P := P) F v).mpr h.toWeakRF
    refine ⟨k, fun B => ?_⟩
    rw [← defectMap F k B]
    exact h.full B

end Diagrams
end Conjectures.Bsd.RfMove

theorem Conjectures.Bsd.ClosureC04RfTransport : (Conjectures.Bsd.RadcomC06Faithful.RFTransport) := by
  constructor
  · intro W V wv vv F hf X P h
    have v : X.Valid := h.toWeakRF.toSharpRF.toPeriodRF.toBaseRF.toRFLaws.valid
    exact (Conjectures.Bsd.RfMove.rfIff (P := P) F v).mp h
  · intro W V wv vv F hf X P v h
    exact (Conjectures.Bsd.RfMove.rfIff (P := P) F v).mpr h
