import Mathlib
import Conjectures.Bsd.ClosureExportRadcomBook2Keep

noncomputable section
open Conjectures.Bsd
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.Book2Keep

namespace BookTransportProof

section Maps
variable {C D : Sheet} (M : C.Map D) [M.Total]

private theorem dom (X : C.Ob) : M.Dom X := Sheet.Map.Total.all (F := M) X

private theorem onArr {f : C.Arr} {X Y} (h : f.On X Y) :
    (M.arr f).On (M.ob X) (M.ob Y) :=
  ⟨(M.src_arr f).trans (congrArg M.ob h.src), (M.tgt_arr f).trans (congrArg M.ob h.tgt)⟩

private theorem mapComp (g f : C.Arr) (h : f.tgt = g.src) :
    M.arr (g.comp f) = (M.arr g).comp (M.arr f) :=
  M.arr_comp' g f h (dom M _) (dom M _) (dom M _)

variable [M.PP]

private theorem botM : M.cut ⊥ = ⊥ := Sheet.Map.PP.bot (F := M)

private theorem fullM (X : C.Ob) : M.cut X.full = (M.ob X).full :=
  Sheet.Map.PP.full (F := M) X (dom M _)

private theorem infM {X : C.Ob} {U V : C.Cut} (h : U ≤ X.full) (k : V ≤ X.full) :
    M.cut (U ⊓ V) = M.cut U ⊓ M.cut V :=
  Sheet.Map.PP.inf (F := M) U V (dom M X) h k

private theorem leM {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    M.cut U ≤ (M.ob X).full := by
  have e := infM M h (le_refl X.full)
  rw [inf_eq_left.mpr h, fullM] at e
  exact inf_eq_left.mp e.symm

private theorem mapM (f : C.Arr) {U} (h : U ≤ f.src.full) :
    M.cut (f.map U) = (M.arr f).map (M.cut U) :=
  Sheet.Map.PP.map (F := M) f U (dom M _) (dom M _) h

private theorem imM (f : C.Arr) : M.cut f.im = (M.arr f).im := by
  rw [Arr.im, mapM M f le_rfl, fullM, Arr.map_full (M.src_arr f)]

private theorem kerM (f : C.Arr) : M.cut f.ker = (M.arr f).ker := by
  have h : M.cut (f.comap ⊥) = (M.arr f).comap (M.cut ⊥) :=
    Sheet.Map.PP.comap (F := M) f ⊥ (dom M _) (dom M _) bot_le
  rw [botM] at h
  exact h

private theorem isoM {f : C.Arr} (h : f.Iso) : (M.arr f).Iso := by
  constructor
  · rw [Arr.Mono, ← kerM, h.mono.ker, botM]
  · rw [Arr.Epi, ← imM, h.epi.im, fullM, M.tgt_arr]

private theorem injM [M.Reflects] {X : C.Ob} {U V : C.Cut}
    (h : U ≤ X.full) (k : V ≤ X.full) (e : M.cut U = M.cut V) : U = V :=
  le_antisymm (Sheet.Map.Reflects.le_of (F := M) (dom M X) h k e.le)
    (Sheet.Map.Reflects.le_of (F := M) (dom M X) k h e.ge)

private theorem isoBack [M.Reflects] {f : C.Arr} (h : (M.arr f).Iso) : f.Iso := by
  constructor
  · apply injM M f.ker_le_full bot_le
    rw [kerM, h.mono.ker, botM]
  · apply injM M f.im_le_full le_rfl
    rw [imM, h.epi.im, M.tgt_arr, fullM]

private theorem injArr [M.Reflects] {f g : C.Arr} (p : f.Par g)
    (e : M.arr f = M.arr g) : f = g := by
  have h : M.arr (f + -g) = M.arr (g + -g) := by
    rw [M.arr_add' f (-g) p (dom M _) (dom M _),
      M.arr_add' g (-g) ⟨rfl, rfl⟩ (dom M _) (dom M _), e]
  have hk : (f - g).ker = f.src.full := by
    apply injM M (f - g).ker_le_full (le_refl f.src.full)
    change M.cut (f + -g).ker = _
    rw [kerM, h, ← kerM, Arr.add_neg_arr, Ob.ker_zero, p.src]
  apply Arr.ext_mem p
  intro x hx
  have hx' : x ∈ (f - g).ker := by rw [hk]; exact hx
  exact sub_eq_zero.mp ((Arr.sub_apply p x).symm.trans (Arr.mem_ker.mp hx').2)

variable [C.Ab] [D.Ab] [C.Tensor] [D.Tensor] [C.Tag] [D.Tag] [M.Sym] [M.Strict]

private theorem subM (X : C.Ob) {U} (h : U ≤ X.full) :
    M.ob (X.sub U) = (M.ob X).sub (M.cut U) := by
  have e : M.arr (X.incl U) = (M.ob X).incl (M.cut U) :=
    Sheet.Map.StrictSub.incl (F := M) X U (dom M _) (dom M _) h
  exact (M.src_arr _).symm.trans (congrArg Arr.src e)

private theorem mulM (X Y : C.Ob) : M.ob (X * Y) = M.ob X * M.ob Y := by
  have h : (M.split X Y).On (M.ob (X * Y)) (M.ob X * M.ob Y) := M.splits.split_on X Y
  rw [Sheet.Map.StrictMul.split_id (F := M) X Y (dom M _) (dom M _)] at h
  exact h.src.symm

private theorem powM (X : C.Ob) (n : ℕ) : M.ob (X ^ n) = M.ob X ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have h : M.unit.On (M.ob 1) 1 := M.splits.unit_on
    rw [Sheet.Map.StrictMul.unit_one (F := M), ← Tensor.id_one (C := D)] at h
    exact h.src.symm
  | succ n ih => rw [pow_succ, pow_succ, mulM, ih]

private theorem arrMul (f g : C.Arr) : M.arr (f * g) = M.arr f * M.arr g := by
  have h : (M.arr f * M.arr g).comp (M.split f.src g.src) =
      (M.split f.tgt g.tgt).comp (M.arr (f * g)) :=
    Sheet.Map.Sym.natural (F := M) f g (dom M _) (dom M _) (dom M _) (dom M _)
  rw [Sheet.Map.StrictMul.split_id (F := M) _ _ (dom M _) (dom M _),
    Sheet.Map.StrictMul.split_id (F := M) _ _ (dom M _) (dom M _),
    Arr.comp_id (f := M.arr f * M.arr g) (X := M.ob f.src * M.ob g.src) (by rw [Tensor.src_mul, M.src_arr, M.src_arr]),
    Arr.id_comp (f := M.arr (f * g)) (X := M.ob f.tgt * M.ob g.tgt) (by rw [M.tgt_arr, Tensor.tgt_mul, mulM])] at h
  exact h.symm

private theorem swapM (X Y : C.Ob) : M.arr (X.swap Y) = (M.ob X).swap (M.ob Y) := by
  have h : ((M.ob X).swap (M.ob Y)).comp (M.split X Y) =
      (M.split Y X).comp (M.arr (X.swap Y)) :=
    Sheet.Map.Sym.swap (F := M) X Y (dom M _) (dom M _)
  have on : (X.swap Y).On (X * Y) (Y * X) := Tensor.braid_on X Y
  rw [Sheet.Map.StrictMul.split_id (F := M) _ _ (dom M _) (dom M _),
    Sheet.Map.StrictMul.split_id (F := M) _ _ (dom M _) (dom M _),
    Arr.comp_id (f := (M.ob X).swap (M.ob Y)) (Tensor.braid_on _ _).src,
    Arr.id_comp (f := M.arr (X.swap Y)) (X := M.ob Y * M.ob X) (by rw [M.tgt_arr, on.tgt, mulM])] at h
  exact h.symm

private theorem cutMul [C.Rectangle] [D.Rectangle] {X Y : C.Ob} {U : C.Cut}
    (h : U ≤ X.full) : M.cut (U * Y.full) = M.cut U * (M.ob Y).full := by
  have aux {E : Sheet} [E.Ab] [E.Tensor] [E.Rectangle] {A : E.Ob} {T : E.Cut}
      (B : E.Ob) (ht : T ≤ A.full) : (A.incl T * B.id).im = T * B.full := by
    rw [Arr.im, Tensor.src_mul, Rectangle.full_mul, Rectangle.map_mul le_rfl le_rfl,
      Arr.map_full rfl, Arr.map_full rfl, Ob.im_incl ht, Ob.im_id]
  rw [← aux Y h, imM, arrMul, M.arr_id' Y (dom M _),
    Sheet.Map.StrictSub.incl (F := M) X U (dom M _) (dom M _) h, aux _ (leM M h)]

end Maps

section Graph
variable {C D : Sheet}

private theorem ofGraph (X : C.Ob) (U : C.Cut) (hu : U ≤ (X.plus X).full)
    (hp : (X.fst X).map U = X.full) (hk : U ⊓ (X.fst X).ker = ⊥) :
    ∃ f : C.Arr, f.On X X ∧ ∀ z ∈ U, f (X.fst X z) = X.snd X z := by
  have ex (x : C.El) : ∃ z ∈ U, X.fst X z = X.id x := by
    apply Arr.mem_map.mp
    rw [hp]
    exact X.id_mem x
  choose z hz he using ex
  have uniq {a b : C.El} (ha : a ∈ U) (hb : b ∈ U) (e : X.fst X a = X.fst X b) :
      a = b := by
    apply sub_eq_zero.mp
    have hab := U.sub_mem ha hb
    have hk' : a - b ∈ (X.fst X).ker :=
      Arr.mem_ker.mpr ⟨hu hab, by rw [map_sub, e, sub_self]⟩
    have hboth : a - b ∈ U ⊓ (X.fst X).ker := Cut.mem_inf.mpr ⟨hab, hk'⟩
    rw [hk] at hboth
    exact Cut.mem_bot.mp hboth
  let l : C.El →+ C.El :=
    { toFun := z
      map_zero' := uniq (hz 0) (U.zero_mem) (by rw [he, map_zero, map_zero])
      map_add' := fun a b => uniq (hz _) (U.add_mem (hz a) (hz b))
        (by rw [he, map_add, map_add, he, he]) }
  let r := (X.snd X).run.comp l
  have hl (a : C.El) (ha : a ∈ U) : z (X.fst X a) = a :=
    uniq (hz _) ha ((he _).trans (Ob.id_apply (Ob.fst_mem a)))
  have good : r ∈ C.arrows X X := by
    apply C.graph_rule
    · intro x
      change X.snd X (z (X.id x)) = X.snd X (z x)
      rw [uniq (hz (X.id x)) (hz x) (by rw [he, he, Ob.id_apply (X.id_mem x)])]
    · exact fun x => Ob.snd_mem (z x)
    · have eg : (C.fiber X).map (C.inl X X + (C.inr X X).comp r) = U.sg := by
        apply AddSubgroup.ext
        intro a
        change (∃ x ∈ X.full, X.zip X x (X.snd X (z x)) = a) ↔ a ∈ U
        constructor
        · rintro ⟨x, hx, rfl⟩
          have ez := Ob.unzip (X := X) (Y := X) (z x) (hu (hz x))
          rw [he, Ob.id_apply hx] at ez
          rw [ez]
          exact hz x
        · intro ha
          exact ⟨X.fst X a, Ob.fst_mem a, by rw [hl a ha, Ob.unzip a (hu ha)]⟩
      rw [eg]
      exact U.adm
  refine ⟨⟨X, X, r, good⟩, ⟨rfl, rfl⟩, ?_⟩
  intro a ha
  exact congrArg (X.snd X).run (hl a ha)

private theorem liftArr (M : C.Map D) [M.Total] [M.PP] [M.IsEquiv] [M.StrictAdd]
    [C.Reg] (X : C.Ob) (g : D.Arr) (hg : g.On (M.ob X) (M.ob X)) :
    ∃ f : C.Arr, f.On X X ∧ M.arr f = g := by
  let Y := M.ob X
  have fst : M.arr (X.fst X) = Y.fst Y :=
    Sheet.Map.StrictAdd.fst (F := M) X X (dom M _) (dom M _)
  have snd : M.arr (X.snd X) = Y.snd Y :=
    Sheet.Map.StrictAdd.snd (F := M) X X (dom M _) (dom M _)
  have plus : M.ob (X.plus X) = Y.plus Y :=
    (M.src_arr (X.fst X)).symm.trans (congrArg Arr.src fst)
  obtain ⟨U, hu, eu⟩ := Sheet.Map.CutSurj.cut_surj (F := M) (X.plus X)
    (dom M _) g.graph (by rw [plus]; exact hg.graph_le_full)
  have hp : (X.fst X).map U = X.full := by
    apply injM M (Arr.map_le_full (X.fst X) U) (le_refl X.full)
    rw [mapM M (X.fst X) hu, fst, eu, fullM]
    refine le_antisymm (Arr.map_le_full _ _) ?_
    intro x hx
    exact Arr.mem_map.mpr ⟨Y.zip Y x (g x),
      (hg.zip_mem_graph (hg.apply_mem x)).mpr rfl, (Ob.fst_zip ..).trans (Ob.id_apply hx)⟩
  have hk : U ⊓ (X.fst X).ker = ⊥ := by
    apply injM M (inf_le_left.trans hu) bot_le
    rw [infM M hu (X.fst X).ker_le_full, eu, kerM, fst, botM]
    apply bot_unique
    intro z hz
    obtain ⟨hz', ez⟩ := hg.mem_graph.mp (Cut.mem_inf.mp hz).1
    have e := (Arr.mem_ker.mp (Cut.mem_inf.mp hz).2).2
    change Y.fst Y z = 0 at e
    change g (Y.fst Y z) = Y.snd Y z at ez
    rw [e, map_zero] at ez
    apply Cut.mem_bot.mpr
    calc
      z = Y.zip Y (Y.fst Y z) (Y.snd Y z) := (Ob.unzip z hz').symm
      _ = 0 := by rw [e, ← ez, Ob.zip_zero_zero]
  obtain ⟨f, hf, ef⟩ := ofGraph X U hu hp hk
  let i := (X.plus X).incl U
  have hi : i.tgt = X.plus X := Ob.tgt_incl _ _
  have hcomp : f.comp ((X.fst X).comp i) = (X.snd X).comp i :=
    Arr.ext rfl hf.tgt fun x => ef _ (Ob.incl_apply_mem _ _ x)
  have eq := congrArg M.arr hcomp
  rw [mapComp M f ((X.fst X).comp i) hf.src.symm, mapComp M (X.fst X) i hi, mapComp M (X.snd X) i hi, fst, snd] at eq
  have hIm : (M.arr i).im = g.graph := (imM M i).symm.trans
    ((congrArg M.cut (Ob.im_incl hu)).trans eu)
  apply Exists.intro f
  refine ⟨hf, (onArr M hf).ext hg ?_⟩
  intro x hx
  have hz : Y.zip Y x (g x) ∈ (M.arr i).im := by
    rw [hIm]
    exact (hg.zip_mem_graph (hg.apply_mem x)).mpr rfl
  obtain ⟨a, _, ea⟩ := Arr.mem_im.mp hz
  have t := Arr.congr_apply eq a
  simp only [Arr.comp_apply, ea, Ob.fst_zip, Ob.snd_zip] at t
  have ex : Y.id x = x := Ob.id_apply hx
  have eg : Y.id (g x) = g x := Ob.id_apply (hg.apply_mem x)
  exact (congrArg (M.arr f).run ex.symm).trans (t.trans eg)

end Graph

section Flags
variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {U : C.Cut} {V : D.Cut} {f : C.Cut → D.Cut} {p : U.Flag → V.Flag}

private theorem transferFil {L K : Type*} [RankLat L] [RankLat K]
    {a : ℝ → L} {b : ℝ → K} (ha : IsFil a) (ht : total K = total L)
    (hl : ∀ t, len (b t) = len (a t))
    (hg : ∀ s t, gap (b s) (b t) = gap (a s) (a t)) : IsFil b := by
  constructor
  · intro s t h
    exact gap_eq_zero.mp ((hg t s).trans (gap_of_le (ha.anti h)))
  · intro t
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hd, h⟩ := Metric.continuousWithinAt_iff.mp (ha.left t) ε hε
    refine ⟨δ, hd, fun s hs hst => ?_⟩
    rw [dist_eq_d1, d1, hg, hg, ← d1_eq, ← dist_eq_d1]
    exact h hs hst
  · simp only [tailLen, hl, ht]
    exact ha.tail

private theorem lenF (v : ViaEmbed 1 f p) {A} (ha : A ≤ U) : len (f A) = len A :=
  (v.len_f ha).trans (one_mul _)

private theorem gapF (v : ViaEmbed 1 f p) {A B} (ha : A ≤ U) (hb : B ≤ U) :
    gap (f A) (f B) = gap A B := by
  rw [gap_eq, ← v.inf_f ha hb, lenF v ha, lenF v (inf_le_left.trans ha), gap_eq]

private theorem leF (v : ViaEmbed 1 f p) {A} (ha : A ≤ U) : f A ≤ V := by
  rw [← v.top, ← gap_eq_zero, gapF v ha le_rfl, gap_of_le ha]

private theorem level (v : ViaEmbed 1 f p) (x : U.Flag) (t : ℝ) :
    (p x).atCut t = f (x.atCut t) := by
  let b : ℝ → Set.Iic V := fun s => V.bound (f (x.atCut s))
  have eb (s) : (b s).val = f (x.atCut s) := inf_eq_left.mpr (leF v (x.atCut_le s))
  have hf : IsFil b := by
    apply transferFil (isFil_cut x)
    · change len V = len U
      exact (congrArg len v.top.symm).trans (lenF v le_rfl)
    · intro s
      change len (b s).val = len (x.atCut s)
      rw [eb, lenF v (x.atCut_le s)]
    · intro s r
      change gap (b s).val (b r).val = gap (x.atCut s) (x.atCut r)
      rw [eb, eb, gapF v (x.atCut_le s) (x.atCut_le r)]
  rw [v.eq]
  change (cut (assemble V.Flag b) t).val = _
  rw [cut_assemble (X := V.Flag) hf]
  exact eb t

private theorem pullFlag (v : ViaEmbed 1 f p) (y : V.Flag)
    (h : ∀ t, ∃ a : Set.Iic U, f a.val = y.atCut t) : ∃ x, p x = y := by
  choose b hb using h
  have hf : IsFil b := by
    apply transferFil (isFil_cut y)
    · change len U = len V
      rw [← v.top, lenF v le_rfl]
    · intro s
      change len (b s).val = len (y.atCut s)
      rw [← hb, lenF v (b s).property]
    · intro s r
      change gap (b s).val (b r).val = gap (y.atCut s) (y.atCut r)
      rw [← hb, ← hb, gapF v (b s).property (b r).property]
  obtain ⟨x, hx⟩ := exists_cut (X := U.Flag) b hf
  refine ⟨x, atCut_ext fun t => ?_⟩
  rw [level v]
  have e : x.atCut t = (b t).val := congrArg Subtype.val (congrFun hx t)
  rw [e, hb]

private theorem zeroF (v : ViaEmbed 1 f p) : p 0 = 0 := by
  apply atCut_ext
  intro t
  rw [level v]
  change f (cut (0 : U.Flag) t).val = (cut (0 : V.Flag) t).val
  rw [cut_zero, cut_zero]
  split
  · exact v.top
  · exact v.bot

private theorem calls (v : ViaEmbed 1 f p) (x y : U.Flag) (s : ℝ) :
    call (p x) (p y) s = call x y s := by
  unfold call
  rw [← integral_gap_cut, ← integral_gap_cut y (shift x s)]
  apply congrArg (fun q : ℝ → ℝ => ∫ t, q t)
  funext t
  rw [cut_shift, cut_shift]
  change gap ((p y).atCut t) ((p x).atCut (t - s)) = gap (y.atCut t) (x.atCut (t - s))
  rw [level v, level v, gapF v (y.atCut_le t) (x.atCut_le _)]

private theorem lawF (v : ViaEmbed 1 f p) (x y : U.Flag) :
    displ (p x) (p y) = displ x y := by
  unfold displ
  simp only [calls v]

private theorem distF (v : ViaEmbed 1 f p) (x y : U.Flag) :
    dist (p x) (p y) = dist x y := by
  have h : dist (p x) (p y) ^ 2 = dist x y ^ 2 := by
    rw [← area_bt, ← area_bt x y]
    unfold area
    simp only [calls v]
  nlinarith [dist_nonneg (x := p x) (y := p y), dist_nonneg (x := x) (y := y)]

end Flags

section Geometry
variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)

private theorem etaCut (A : W.C.Ob) {U} (h : U ≤ A.full) :
    V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  have e : F.c.arr (A.incl U) = (F.c.ob A).incl (F.c.cut U) :=
    Sheet.Map.StrictSub.incl (F := F.c) A U (dom F.c _) (dom F.c _) h
  have q := congrArg Arr.im (F.toMap.eta_arr (A.incl U))
  rw [e, ← imM, ← imM F.g, ← imM W.η, Ob.im_incl h, Ob.im_incl (leM F.c h)] at q
  exact q

private theorem via {A : W.C.Ob} {B : V.C.Ob} (e : F.c.ob A = B) :
    ViaEmbed 1 F.g.cut (send F A B) := by
  have hl {U} (h : U ≤ (W.η.ob A).full) : len (F.g.cut U) = len U := by
    rw [← Ob.rk_sub _ _ (leM F.g h), ← subM F.g _ h, F.toMap.rk, Ob.rk_sub _ _ h]
  refine { nonneg := zero_le_one
           bot := botM F.g
           top := by rw [fullM, ← e, F.toMap.eta_ob]
           gap_f := ?_
           eq := fun _ => rfl
           len_f := fun h => (hl h).trans (one_mul _).symm
           inf_f := fun h k => infM F.g h k }
  intro U T h k
  rw [one_mul, gap_eq, ← infM F.g h k, hl h, hl (inf_le_left.trans h), gap_eq]

private def pen {L : Type*} (X : L) (m : ℝ) : Pens (Fin 1) L :=
  ⟨fun _ => 2 * m, fun _ => X⟩

private theorem boundP {A : W.C.Ob} (ha : W.Bundle A) (X : W.G.Cut)
    {m : ℝ} (hm : 0 ≤ m) (a : ℝ) :
    (W.D A).P (pen X m) m ≤ a + m * len X ↔
      ∀ Y, W.Reg A Y → W.deg A Y ≤ a + m * dist Y X := by
  let q := ((W.D A).penalize (pen X m)).score (-m)
  have eq (Y : W.G.Cut) : q Y = W.deg A Y - m * dist Y X + m * len X := by
    change W.deg A Y - (pen X m).loss Y - -m * len Y = _
    simp only [Pens.loss, pen, Fin.sum_univ_one, Cut.dist_eq, d1, gap_eq, inf_comm X Y]
    ring
  have hb : W.Reg A ⊥ := ⟨⟨ha, bot_le⟩, ⊥, bot_le, botM W.η⟩
  change sSup (q '' {Y | W.Reg A Y}) ≤ _ ↔ _
  obtain ⟨c, hc⟩ := Coh.Metric.bdd (W := W) ha
  have bd : BddAbove (q '' {Y | W.Reg A Y}) := by
    refine ⟨c + m * len X, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    rw [eq]
    exact add_le_add (le_trans (sub_le_self _ (mul_nonneg hm dist_nonneg)) (hc hY)) le_rfl
  constructor
  · intro h Y hy
    have t := (le_csSup bd (Set.mem_image_of_mem q (show Y ∈ {Z | W.Reg A Z} from hy))).trans h
    rw [eq] at t
    linarith only [t]
  · intro h
    have ne : (q '' {Y | W.Reg A Y}).Nonempty := ⟨q ⊥, ⊥, hb, rfl⟩
    refine csSup_le ne ?_
    rintro _ ⟨Y, hY, rfl⟩
    rw [eq]
    linarith only [h Y hY]

private theorem recover {A : W.C.Ob} (ha : W.Bundle A) (X : W.G.Cut) (r : ℝ) :
    W.Reg A X ∧ r ≤ W.deg A X ↔
      ∀ (m : ℝ), 0 ≤ m → ∀ a : ℝ, (W.D A).P (pen X m) m ≤ a + m * len X → r ≤ a := by
  constructor
  · rintro ⟨hx, hr⟩ m hm a h
    simpa using hr.trans ((boundP ha X hm a).mp h X hx)
  · intro h
    by_contra hn
    have op := (Coh.Metric.closed (W := W) ha).isOpen_compl
    obtain ⟨δ, hd, ball⟩ := Metric.isOpen_iff.mp op (X, r) hn
    let a := r - δ / 2
    obtain ⟨c, hc⟩ := Coh.Metric.bdd (W := W) ha
    let m := max 0 ((c - a) / δ)
    have hm : 0 ≤ m := le_max_left _ _
    have lt : a < r := by unfold a; linarith
    apply lt.not_ge
    apply h m hm a
    apply (boundP ha X hm a).mpr
    intro Y hy
    rcases lt_or_ge (dist Y X) δ with hnear | hfar
    · have small : W.deg A Y < a := by
        by_contra! hn'
        have d : dist (Y, a) (X, r) < δ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_of_neg (sub_neg.mpr lt)]
          exact ⟨hnear, by unfold a; linarith⟩
        exact ball (Metric.mem_ball.mpr d) ⟨hy, hn'⟩
      exact small.le.trans (le_add_of_nonneg_right (mul_nonneg hm dist_nonneg))
    · have h1 : c - a ≤ m * δ := (div_le_iff₀ hd).mp (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_left hfar hm
      linarith only [hc hy, h1, h2]

private theorem recoverMap {A : W.C.Ob} (ha : W.Bundle A) {X : W.G.Cut}
    (hx : X ≤ (W.η.ob A).full) (r : ℝ) :
    (V.Reg (F.c.ob A) (F.g.cut X) ∧ r ≤ V.deg (F.c.ob A) (F.g.cut X)) ↔
      W.Reg A X ∧ r ≤ W.deg A X := by
  rw [recover (F.toMap.bundle ha), recover ha, lenF (via F (A := A) rfl) hx]
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  have eq : (V.D (F.c.ob A)).P (pen (F.g.cut X) m) m = (W.D A).P (pen X m) m :=
    F.P_fin ha (pen X m) m (fun _ => mul_nonneg (by norm_num) hm) (fun _ => hx)
  rw [eq]

private theorem clearMap {A : W.C.Ob} {B : V.C.Ob} (e : F.c.ob A = B)
    (ha : W.Bundle A) (x : (W.η.ob A).Flag) :
    BookClear V B (send F A B x) ↔ BookClear W A x := by
  subst B
  unfold BookClear
  apply forall_congr'
  intro t
  rw [level (via F rfl)]
  have h := recoverMap F ha (x.atCut_le t)
  constructor
  · rintro ⟨hy, ey⟩
    obtain ⟨hx, hx0⟩ := (h 0).mp ⟨hy, ey.ge⟩
    exact ⟨hx, le_antisymm (((h _).mpr ⟨hx, le_rfl⟩).2.trans ey.le) hx0⟩
  · rintro ⟨hx, ex⟩
    obtain ⟨hy, hy0⟩ := (h 0).mpr ⟨hx, ex.ge⟩
    exact ⟨hy, le_antisymm (((h _).mp ⟨hy, le_rfl⟩).2.trans ex.le) hy0⟩

private theorem neutralMap {A : W.C.Ob} (ha : W.Neutral A) : V.Neutral (F.c.ob A) := by
  refine ⟨F.toMap.bundle ha.bundle, by rw [F.toMap.d, ha.eq, zero_mul], ?_⟩
  intro Y hy
  have h := (boundP ha.bundle ⊥ (le_refl (0 : ℝ)) 0).mpr
    (fun Z hz => by simpa using ha.le hz)
  have e : (V.D (F.c.ob A)).P (pen (F.g.cut ⊥) 0) 0 = (W.D A).P (pen ⊥ 0) 0 :=
    F.P_fin ha.bundle (pen ⊥ 0) 0 (fun _ => by simp [pen]) (fun _ => bot_le)
  have b := (boundP (F.toMap.bundle ha.bundle) (F.g.cut ⊥) (le_refl (0 : ℝ)) 0).mp
    (by rw [e]; simpa using h)
  simpa using b Y hy

variable [W.Dense] [W.Trimmed] [F.Trim]

private theorem bundleBack {A : W.C.Ob} (h : V.Bundle (F.c.ob A)) : W.Bundle A := by
  letI : F.c.IsEquiv := Strong.Trim.equiv (F := F)
  apply (W.bundle_iff A).mpr
  intro U hu e
  apply injM F.c hu bot_le
  rw [botM]
  apply (V.bundle_iff _).mp h (leM F.c hu)
  rw [etaCut F A hu, e, botM]

private theorem clearBack {A : W.C.Ob} {B : V.C.Ob} (e : F.c.ob A = B)
    (y : (V.η.ob B).Flag) (hy : BookClear V B y) :
    ∃ x : (W.η.ob A).Flag, BookClear W A x ∧ send F A B x = y := by
  subst B
  letI : F.c.IsEquiv := Strong.Trim.equiv (F := F)
  have ha := bundleBack F (A := A) (hy 0).1.bundle
  have lift (t : ℝ) : ∃ a : Set.Iic (W.η.ob A).full, F.g.cut a.val = y.atCut t := by
    obtain ⟨U, hu, eu⟩ := (hy t).1.lift
    obtain ⟨T, ht, et⟩ := Sheet.Map.CutSurj.cut_surj (F := F.c) A (dom F.c _) U hu
    refine ⟨⟨W.η.cut T, leM W.η ht⟩, ?_⟩
    exact (etaCut F A ht).symm.trans ((congrArg V.η.cut et).trans eu)
  obtain ⟨x, ex⟩ := pullFlag (via F (A := A) rfl) y lift
  exact ⟨x, (clearMap F rfl ha x).mp (ex.symm ▸ hy), ex⟩

end Geometry

section Uniformity
variable {A α β : Type} {f : A → α} {g : A → β}

private theorem postUniform (h : Uniform f) (e : α ≃ β) : Uniform (fun a => e (f a)) := by
  intro j
  have eq : {a // e (f a) = j} ≃ {a // f a = e.symm j} :=
    Equiv.subtypeEquivRight fun _ => e.apply_eq_iff_eq_symm_apply
  rw [Nat.card_congr eq, ← Nat.card_congr e]
  exact h _

private theorem preUniform {B : Type} (h : Uniform f) (e : B ≃ A) : Uniform (f ∘ e) := by
  intro j
  have eq : {b // (f ∘ e) b = j} ≃ {a // f a = j} :=
    Equiv.subtypeEquivOfSubtype (p := fun a => f a = j) e
  rw [Nat.card_congr eq, Nat.card_congr e]
  exact h _

private theorem firstUniform [Finite A] [Nonempty A]
    (h : Uniform (fun a => (f a, g a))) : Uniform f := by
  classical
  let a : A := Classical.choice ‹Nonempty A›
  have pos := h (f a, g a)
  rw [Nat.card_prod] at pos
  have hb : Nat.card β ≠ 0 := by
    intro hz
    rw [hz, mul_zero, mul_zero] at pos
    exact (Nat.card_pos (α := A)).ne' pos.symm
  letI : Finite β := Nat.finite_of_card_ne_zero hb
  letI := Fintype.ofFinite β
  intro i
  let T := fun j : β => {x // (f x, g x) = (i, j)}
  let e : {x // f x = i} ≃ Σ j, T j :=
    { toFun := fun x => ⟨g x.val, x.val, Prod.ext x.property rfl⟩
      invFun := fun y => ⟨y.2.val, congrArg Prod.fst y.2.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨j, x, hx⟩
        have eg : g x = j := congrArg Prod.snd hx
        subst j
        rfl }
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb)
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_mul, Finset.sum_mul]
  have ht (j : β) : Nat.card (T j) * Nat.card α * Nat.card β = Nat.card A := by
    rw [mul_assoc, ← Nat.card_prod]
    exact h (i, j)
  simp only [ht, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card (α := β), Nat.mul_comm]

private theorem padUniform {n m k : ℕ} (h : n + m = k) {r : Wire n → α}
    (hr : Uniform r) : Uniform (Wire.pad h r) := by
  have u : Uniform (fun w : Wire n × Wire m => r w.1) := by
    intro i
    let e : {w : Wire n × Wire m // r w.1 = i} ≃ {x // r x = i} × Wire m :=
      { toFun := fun w => (⟨w.val.1, w.property⟩, w.val.2)
        invFun := fun w => ⟨(w.1.val, w.2), w.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, mul_right_comm, hr i]
  exact preUniform u (Wire.zip h).symm

end Uniformity

section Pages
variable {A : Type} {X Y : Type*} [BTCone X] [BTCone Y]
  {p : X → Prop} {q : Y → Prop} (f : X → Y)
  (hz : f 0 = 0) (hd : ∀ x y, dist (f x) (f y) = dist x y)
  (hl : ∀ x y, displ (f x) (f y) = displ x y)

include hz hd hl in
private theorem forwardPage (P : Page A X p) (ok : ∀ x, p x → q (f x)) :
    ∃ Q : Page A Y q, ∀ {α : Type} (r : A → α), Q.read r = f (P.read r) := by
  have add := similarity_cadd hz (c := 1) (fun x y => (hd x y).trans (one_mul _).symm)
  have zero (x : X) : displ 0 (f x) = displ 0 x := by
    simpa only [hz] using hl 0 x
  refine ⟨{ read := fun r => f (P.read r)
            read_map := fun h e => congrArg f (P.read_map h e)
            read_joint := fun h => (congrArg f (P.read_joint h)).trans (add _ _)
            read_ok := fun h => ok _ (P.read_ok h)
            displ_zero := fun h => (zero _).trans (P.displ_zero h)
            opp := ?_
            displ_read := ?_
            dist_le_info := ?_ }, fun _ => rfl⟩
  · intro α r h
    obtain ⟨y, hy, dy, ey⟩ := P.opp h
    exact ⟨f y, ok y hy, (zero y).trans dy, by rw [← add, ey, hz]⟩
  · intro α β r s hr hs
    rw [hl, hd, P.displ_read hr hs]
  · intro α _ r s hr hs
    rw [hd]
    exact P.dist_le_info hr hs

include hz hd hl in
private theorem backPage [Finite A] [Nonempty A] (P : Page A Y q)
    (ok : ∀ y, q y → ∃ x, p x ∧ f x = y) :
    ∃ Q : Page A X p, ∀ {α : Type} {r : A → α}, Uniform r → f (Q.read r) = P.read r := by
  classical
  have add := similarity_cadd hz (c := 1) (fun x y => (hd x y).trans (one_mul _).symm)
  have inj : Function.Injective f := by
    intro x y h
    exact dist_eq_zero.mp (by rw [← hd, h, dist_self])
  have zero (x : X) : displ 0 x = displ 0 (f x) := by
    simpa only [hz] using (hl 0 x).symm
  let R {α : Type} (r : A → α) : X :=
    if h : Uniform r then (ok _ (P.read_ok h)).choose else 0
  have spec {α : Type} {r : A → α} (h : Uniform r) : p (R r) ∧ f (R r) = P.read r := by
    unfold R
    rw [dif_pos h]
    exact (ok _ (P.read_ok h)).choose_spec
  have eq {α : Type} {r : A → α} (h : Uniform r) : f (R r) = P.read r := (spec h).2
  refine ⟨{ read := R
            read_map := ?_
            read_joint := ?_
            read_ok := fun h => (spec h).1
            displ_zero := ?_
            opp := ?_
            displ_read := ?_
            dist_le_info := ?_ }, fun h => eq h⟩
  · intro α β r hr e
    apply inj
    rw [eq (postUniform hr e), eq hr, P.read_map hr e]
  · intro α β r s h
    have hr : Uniform r := firstUniform h
    have hs : Uniform s := firstUniform (f := s) (g := r) (postUniform h (Equiv.prodComm α β))
    apply inj
    rw [eq h, add, eq hr, eq hs, P.read_joint h]
  · intro α r hr
    rw [zero, eq hr, P.displ_zero hr]
  · intro α r hr
    obtain ⟨y, hy, dy, ey⟩ := P.opp hr
    obtain ⟨x, hx, ex⟩ := ok y hy
    refine ⟨x, hx, by rw [zero, ex, dy], inj ?_⟩
    rw [add, eq hr, ex, ey, hz]
  · intro α β r s hr hs
    rw [← hl, ← hd, eq hr, eq hs, P.displ_read hr hs]
  · intro α _ r s hr hs
    rw [← hd, eq hr, eq hs]
    exact P.dist_le_info hr hs

end Pages

section Books
variable {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)

private theorem rankMap (A : W.C.Ob) : V.r (F.c.ob A) = W.r A := by
  exact (congrArg Ob.rk (F.toMap.eta_ob A)).trans (F.toMap.rk _)

private theorem injectLevel {A : W.C.Ob} {S T : W.G.Cut}
    (hs : S ≤ (W.η.ob A).full) (ht : T ≤ (W.η.ob A).full)
    (h : F.g.cut S = F.g.cut T) : S = T := by
  have v := via F (A := A) rfl
  apply le_antisymm
  · exact gap_eq_zero.mp (by rw [← gapF v hs ht, h, gap_self])
  · exact gap_eq_zero.mp (by rw [← gapF v ht hs, h, gap_self])

private theorem equivRead {A : W.C.Ob} {B : V.C.Ob} (e : F.c.ob A = B)
    {u : W.C.Arr} (hu : u.On A A) {x y : (W.η.ob A).Flag}
    {x' y' : (V.η.ob B).Flag} (hx : send F A B x = x') (hy : send F A B y = y')
    (t : ℝ) :
    (V.η.arr (F.c.arr u)).map (x'.atCut t) = y'.atCut t ↔
      (W.η.arr u).map (x.atCut t) = y.atCut t := by
  have hs := onArr W.η hu
  have hx' : x.atCut t ≤ (W.η.arr u).src.full := by rw [hs.src]; exact x.atCut_le t
  have ht : (W.η.arr u).map (x.atCut t) ≤ (W.η.ob A).full := by
    exact (Arr.map_le_full _ _).trans (congrArg Ob.full hs.tgt).le
  rw [← hx, ← hy, level (via F e), level (via F e), F.toMap.eta_arr, ← mapM F.g _ hx']
  exact ⟨injectLevel F ht (y.atCut_le t), congrArg F.g.cut⟩

private theorem equivPad {a : W.C.Ob} {b : V.C.Ob} (e : F.c.ob a = b)
    {n m k : ℕ} (h : n + m = k)
    {x : (W.η.ob (a ^ k)).Flag} {y : (W.η.ob (a ^ n)).Flag}
    {x' : (V.η.ob (b ^ k)).Flag} {y' : (V.η.ob (b ^ n)).Flag}
    (hx : send F (a ^ k) (b ^ k) x = x') (hy : send F (a ^ n) (b ^ n) y = y')
    (t : ℝ) :
    x'.atCut t = y'.atCut t * (V.η.ob (b ^ m)).full ↔
      x.atCut t = y.atCut t * (W.η.ob (a ^ m)).full := by
  have ep (i : ℕ) : F.c.ob (a ^ i) = b ^ i := by rw [powM, e]
  have ht : y.atCut t * (W.η.ob (a ^ m)).full ≤ (W.η.ob (a ^ k)).full := by
    rw [← h, pow_add, mulM, Rectangle.full_mul]
    apply sup_eq_right.mp
    rw [← Rectangle.sup_mul, sup_eq_right.mpr (y.atCut_le t)]
  have em := cutMul F.g (Y := W.η.ob (a ^ m)) (y.atCut_le t)
  rw [← F.toMap.eta_ob, ep] at em
  rw [← hx, ← hy, level (via F (ep k)), level (via F (ep n)), ← em]
  exact ⟨injectLevel F (x.atCut_le t) ht, congrArg F.g.cut⟩

private theorem bundlePow {a : W.C.Ob} (ha : W.Bundle a) (n : ℕ) : W.Bundle (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact W.bundle_one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

private theorem forwardBook (b : Book2 W) :
    ∃ b' : Book2 V,
      b'.bit = F.c.ob b.bit ∧
      (∀ {n : ℕ} (g : Equiv.Perm (Wire n)), b'.perm g = F.c.arr (b.perm g)) ∧
      (∀ {n : ℕ} {α : Type} (f : Wire n → α),
        (b'.page n).read f = send F (b.bit ^ n) (b'.bit ^ n) ((b.page n).read f)) := by
  have pages (n : ℕ) :
      ∃ P : Page (Wire n) (V.η.ob (F.c.ob b.bit ^ n)).Flag (BookClear V (F.c.ob b.bit ^ n)),
        ∀ {α : Type} (r : Wire n → α), P.read r =
          send F (b.bit ^ n) (F.c.ob b.bit ^ n) ((b.page n).read r) := by
    have e := powM F.c b.bit n
    have v := via F e
    exact forwardPage (send F (b.bit ^ n) (F.c.ob b.bit ^ n))
      (zeroF v) (distF v) (lawF v) (b.page n)
      (q := BookClear V (F.c.ob b.bit ^ n))
      (fun x => (clearMap F e (bundlePow b.neutral.bundle n) x).mpr)
  choose P hp using pages
  refine ⟨{ bit := F.c.ob b.bit
            neutral := neutralMap F b.neutral
            rank := (rankMap F b.bit).trans b.rank
            perm := fun g => F.c.arr (b.perm g)
            perm_on := ?_
            perm_iso := fun g => isoM F.c (b.perm_iso g)
            perm_refl := ?_
            perm_trans := ?_
            perm_par := ?_
            perm_swap := ?_
            page := P
            perm_read := ?_
            read_pad := ?_ }, rfl, (fun _ => rfl), ?_⟩
  · intro n g
    rw [← powM]
    exact onArr F.c (b.perm_on g)
  · intro n
    rw [b.perm_refl, F.c.arr_id' _ (dom F.c _), powM]
  · intro n g f
    rw [b.perm_trans]
    exact mapComp F.c (b.perm f) (b.perm g) ((b.perm_on g).tgt.trans (b.perm_on f).src.symm)
  · intro n m k h g f
    rw [b.perm_par h, arrMul]
  · intro n m k h h'
    rw [b.perm_swap h h', swapM, powM, powM]
  · intro n α g r hr t
    exact (equivRead F (powM F.c b.bit n) (b.perm_on g)
      (hp n (r ∘ g)).symm (hp n r).symm t).mpr (b.perm_read g hr t)
  · intro n m k α h r hr t
    exact (equivPad F (a := b.bit) rfl h (hp k (Wire.pad h r)).symm
      (hp n r).symm t).mpr (b.read_pad h hr t)
  · intro n α r
    exact hp n r

variable [W.Dense] [W.Trimmed] [F.Trim]

private theorem backBook (b : Book2 V) :
    ∃ b' : Book2 W,
      F.c.ob b'.bit = b.bit ∧
      (∀ {n : ℕ} (g : Equiv.Perm (Wire n)), F.c.arr (b'.perm g) = b.perm g) ∧
      (∀ {n : ℕ} {α : Type} {f : Wire n → α}, Uniform f →
        send F (b'.bit ^ n) (b.bit ^ n) ((b'.page n).read f) = (b.page n).read f) := by
  letI : F.c.IsEquiv := Strong.Trim.equiv (F := F)
  obtain ⟨a, ea⟩ := Strong.Trim.surj (F := F) b.bit
  have ep (n : ℕ) : F.c.ob (a ^ n) = b.bit ^ n := by rw [powM, ea]
  have ha : W.Bundle a := bundleBack F (by rw [ea]; exact b.neutral.bundle)
  have neu : W.Neutral a := by
    refine ⟨ha, ?_, ?_⟩
    · rw [← F.toMap.d, ea, b.neutral.eq, zero_mul]
    · intro X hx
      obtain ⟨hy, he⟩ := (recoverMap F ha hx.le (W.deg a X)).mpr ⟨hx, le_rfl⟩
      rw [ea] at hy he
      rw [zero_mul]
      exact he.trans (b.neutral.le hy)
  have pre (n : ℕ) (g : Equiv.Perm (Wire n)) :
      ∃ u : W.C.Arr, u.On (a ^ n) (a ^ n) ∧ F.c.arr u = b.perm g :=
    liftArr F.c (a ^ n) (b.perm g) (by rw [ep]; exact b.perm_on g)
  choose u hu eu using pre
  have pages (n : ℕ) :
      ∃ P : Page (Wire n) (W.η.ob (a ^ n)).Flag (BookClear W (a ^ n)),
        ∀ {α : Type} {r : Wire n → α}, Uniform r →
          send F (a ^ n) (b.bit ^ n) (P.read r) = (b.page n).read r := by
    have v := via F (ep n)
    exact backPage (send F (a ^ n) (b.bit ^ n)) (zeroF v) (distF v) (lawF v) (b.page n)
      (p := BookClear W (a ^ n)) (clearBack F (ep n))
  choose P hp using pages
  refine ⟨{ bit := a
            neutral := neu
            rank := by rw [← rankMap F, ea, b.rank]
            perm := fun {n} g => u n g
            perm_on := fun {n} g => hu n g
            perm_iso := ?_
            perm_refl := ?_
            perm_trans := ?_
            perm_par := ?_
            perm_swap := ?_
            page := P
            perm_read := ?_
            read_pad := ?_ }, ea, (fun {n} g => eu n g), ?_⟩
  · intro n g
    apply isoBack F.c
    rw [eu]
    exact b.perm_iso g
  · intro n
    apply injArr F.c ((hu n (Equiv.refl (Wire n))).par
      (show (a ^ n).id.On (a ^ n) (a ^ n) from ⟨rfl, rfl⟩))
    rw [eu, b.perm_refl, F.c.arr_id' _ (dom F.c _), ep]
  · intro n g f
    apply injArr F.c ((hu n (g.trans f)).par ((hu n f).comp (hu n g)))
    rw [eu, b.perm_trans, mapComp F.c (u n f) (u n g) ((hu n g).tgt.trans (hu n f).src.symm), eu, eu]
  · intro n m k h g f
    apply injArr F.c
    · apply (hu k (Wire.par h g f)).par
      constructor
      · rw [Tensor.src_mul, (hu n g).src, (hu m f).src, ← pow_add, h]
      · rw [Tensor.tgt_mul, (hu n g).tgt, (hu m f).tgt, ← pow_add, h]
    · rw [eu, b.perm_par h, arrMul, eu, eu]
  · intro n m k h h'
    apply injArr F.c
    · apply (hu k (Wire.swap h h')).par
      have on : ((a ^ n).swap (a ^ m)).On (a ^ n * a ^ m) (a ^ m * a ^ n) :=
        Tensor.braid_on _ _
      rw [← pow_add, ← pow_add, h, h'] at on
      exact on
    · rw [eu, b.perm_swap h h', swapM, ep, ep]
  · intro n α g r hr t
    apply (equivRead F (ep n) (hu n g) (hp n (preUniform hr g)) (hp n hr) t).mp
    rw [eu]
    exact b.perm_read g hr t
  · intro n m k α h r hr t
    exact (equivPad F ea h (hp k (padUniform h hr)) (hp n hr) t).mp (b.read_pad h hr t)
  · intro n α r hr
    exact hp n hr

end Books
end BookTransportProof

open BookTransportProof

theorem Conjectures.Bsd.ClosureBook2TransportTheory : (Conjectures.Bsd.Book2Keep.Book2TransportTheory) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro W V _ _ F A B e
    exact via F e
  · intro W V _ _ F b
    exact forwardBook F b
  · intro W V _ _ _ _ F _ A B e y hy
    exact clearBack F e y hy
  · intro W V _ _ _ _ F _ b
    exact backBook F b
  · rintro W V _ _ F ⟨b⟩
    exact ⟨(forwardBook F b).choose⟩
  · rintro W V _ _ _ _ F _ ⟨b⟩
    exact ⟨(backBook F b).choose⟩
