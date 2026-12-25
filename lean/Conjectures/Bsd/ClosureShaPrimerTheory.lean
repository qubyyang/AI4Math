import Conjectures.Bsd.ClosureExportNsaShaMega

open Conjectures.Bsd.NsaShaMega
open Conjectures.Bsd.SeedC03.ShaFiniteness

noncomputable section

namespace PrimerDegree

open Classical

private def zeroSub {H : Stage} {M : H.Motion} (T : Tower M) : T.Sub where
  sg := ⊥
  adm := by
    intro a b _
    refine ⟨⊥, fun y => ?_⟩
    constructor
    · intro hy
      change y = 0 at hy
      subst y
      exact ⟨0, rfl, map_zero _⟩
    · rintro ⟨x, hx, rfl⟩
      change x.val = 0 at hx
      have he : x = 0 := Subtype.ext hx
      subst x
      exact map_zero _
  closed := by
    intro x hx
    apply T.sep x
    intro a
    obtain ⟨y, hy, hxy⟩ := hx a
    change y = 0 at hy
    subst y
    simpa using hxy
  rolls := by
    intro s x hx
    change x = 0 at hx
    subst x
    exact map_zero (T.roll s)

private lemma zeroIndex {H : Stage} {M : H.Motion} (T : Tower M) (L K : T.Lat) :
    (zeroSub T).idx L K = 0 := by
  have hc : ∀ a b (h : a ≤ b), ((zeroSub T).adm a b h).choose = ⊥ := by
    intro a b h
    refine le_antisymm ?_ bot_le
    intro y hy
    obtain ⟨x, hx, e⟩ := ((zeroSub T).adm a b h).choose_spec y |>.mp hy
    change x.val = 0 at hx
    have he : x = 0 := Subtype.ext hx
    subst x
    change y = 0
    exact e.symm.trans (map_zero _)
  simp only [Tower.Sub.idx]
  split
  · rename_i hab
    have hz := hc _ _ hab
    rw [hz, bot_inf_eq, bot_inf_eq, sub_self, zero_div]
  · rfl

variable {I : Type} {wt : I → ℝ}

private structure Mark (W : WC.Data wt) (F : WC.Face W) : Type 2 where
  amount : ℝ
  nonpos : amount ≤ 0
  trivialIndex : ∀ i U L K, (F.red i U).idx L K = 0

private def value {C : Stage} {X : C.Obj} (r : ℝ) (U : X.Cut) : ℝ :=
  if U = ⊥ then 0 else r

private lemma lower {C : Stage} {X : C.Obj} {r : ℝ} (hr : r ≤ 0) (U : X.Cut) :
    r ≤ value r U := by
  unfold value
  split
  · exact hr
  · exact le_rfl

private def curve (W : WC.Data wt) : WC.Data wt :=
  { W with
    Label := Mark W
    d := fun l U => ↑(value l.amount U) }

private lemma degree (W : WC.Data wt) (A : WC.Bundle (curve W)) (U : A.obj.Cut) :
    A.deg U = ↑(value A.coat.label.amount U) := by
  have hz : ∀ i, (A.red i U).idx (A.base i) (A.coat.origin i) = 0 :=
    fun i => A.coat.label.trivialIndex i U _ _
  unfold WC.Bundle.deg
  simp only [hz, mul_zero, finsum_zero, WithBot.coe_zero, add_zero]
  rfl

private lemma sound (W : WC.Data wt) : WC.Sound (curve W) where
  deg_bot A := by rw [degree W]; simp [value]
  deg_top_ne A := by
    unfold WC.Bundle.Good
    rw [degree W]
    exact WithBot.coe_ne_bot
  val A := by
    intro U V _ _
    rw [ge_iff_le, degree W A U, degree W A V, degree W A (U ⊓ V),
      degree W A (U ⊔ V), ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
    by_cases hu : U = ⊥
    · subst U
      simp [value]
    by_cases hv : V = ⊥
    · subst V
      simp [value]
    rw [show value A.coat.label.amount U = A.coat.label.amount from ite_eq_right hu,
        show value A.coat.label.amount V = A.coat.label.amount from ite_eq_right hv]
    exact add_le_add (lower A.coat.label.nonpos _) (lower A.coat.label.nonpos _)

private def bundle (W : WC.Data wt) (X : W.C.Obj) (loc : ∀ i, Tower (W.motion i))
    (base : ∀ i, (loc i).Lat) (r : ℝ) (hr : r ≤ 0) : WC.Bundle (curve W) :=
  ⟨⟨⟨X, loc, fun i _ => zeroSub (loc i), fun i _ _ _ =>
      show (zeroSub (loc i)).sg ≤ (zeroSub (loc i)).sg from le_rfl⟩, base⟩,
    ⟨base, Filter.Eventually.of_forall (fun _ => rfl),
      ⟨r, hr, fun i _ L K => zeroIndex (loc i) L K⟩⟩⟩

private lemma neutral (W : WC.Data wt) (A : WC.Bundle W) :
    (bundle W A.obj A.loc A.base 0 le_rfl).Semistable := by
  constructor
  · unfold WC.Bundle.Neutral
    rw [degree W]
    change (↑(value 0 (⊤ : A.obj.Cut)) : WithBot ℝ) = 0
    simp [value]
  · intro U
    rw [degree W]
    change (↑(value 0 U) : WithBot ℝ) ≤ 0
    simp [value]

variable {D : Script} {W : WC.Data D.wt} {s : Stamp}

private def plate (P : Plate D W s) : Plate D (curve W) s where
  obj := P.obj
  loc := P.loc
  red := P.red
  red_mono := P.red_mono
  base := P.base
  enf := P.enf
  enf_fin := P.enf_fin
  can := fun _ => bundle W P.obj P.loc P.base (-1) (by norm_num)
  sep := fun _ => bundle W P.obj P.loc P.base (-1) (by norm_num)
  act := P.act
  vert := P.vert
  hot := P.hot
  pr := P.pr
  cal_top := by
    unfold WC.Bundle.Good
    rw [degree W]
    exact WithBot.coe_ne_bot
  le_enf := P.le_enf
  can_obj := fun _ => rfl
  sep_obj := fun _ => rfl
  can_loc := fun _ _ => rfl
  can_base := fun _ _ => rfl
  block := fun b i => P.block b i

private lemma fee (P : Plate D W s) (a b : ℝ)
    (f : Stage.Obj.Hom ((plate P).can a).obj ((plate P).can b).obj) :
    WC.Bundle.Fee ((plate P).can a) ((plate P).can b) f 0 := by
  intro U _
  constructor
  · unfold WC.Bundle.Good
    rw [degree W]
    exact WithBot.coe_ne_bot
  · rw [degree W, degree W, WithBot.coe_zero, add_zero, WithBot.coe_le_coe]
    change value (-1) U ≤ value (-1) (f.map U)
    by_cases h : U = ⊥
    · subst U
      have hm : f.map ⊥ = ⊥ := Stage.Obj.Cut.sg_injective (AddSubgroup.map_bot f.toAdd)
      simp [hm, value]
    · rw [show value (-1) U = -1 from ite_eq_right h]
      exact lower (by norm_num) _

private lemma full (P : Plate D W s) (h : P.Full) : (plate P).Full where
  rank_vert := fun ht => h.rank_vert ht
  enf_maps := fun ht => h.enf_maps ht
  integral := fun _ a b _ => fee P a b _

private def cabinet (C : Cabinet D) : Cabinet D where
  W := curve C.W
  sound := sound C.W
  menu := C.menu
  slot := fun t => plate (C.slot t)
  full := fun t => full (C.slot t) (C.full t)
  V := fun a => bundle C.W (C.V a).obj (C.V a).loc (C.V a).base 0 le_rfl
  neutral := fun a => neutral C.W (C.V a)
  ev := C.ev
  surj := C.surj
  inj := C.inj
  send := C.send
  ev_send := C.ev_send
  radix := C.radix
  res := C.res
  res_ev := C.res_ev
  res_act := C.res_act

private lemma impossible [TapeTheory] [FlagTheory.{1}] [PriceTheory] (S : Square D) :
    False := by
  let t := S.long 0
  have hn : (⊤ : (S.slot t).obj.Cut) ≠ ⊥ := by
    intro e
    have h := S.slot_vol t
    unfold Stage.Obj.vol at h
    rw [e] at h
    have hz : Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (⊥ : (S.slot t).obj.Cut) = 0 :=
      S.W.C.wt_bot (S.slot t).obj.mark
    exact t.val.width_pos.ne (hz.symm.trans h)
  let C := cabinet S.toCabinet
  have hv : (Fee.ordinary (D := D) t.val).Valid C.menu :=
    ⟨t.property, by intro p hp; cases hp⟩
  have h := PriceTheory.fee_nonneg C (Fee.ordinary t.val)
  rw [Cabinet.fee, dite_eq_left hv] at h
  change 0 ≤ ((plate (S.slot t)).can t.val.width).mass at h
  unfold WC.Bundle.mass WC.Bundle.price at h
  rw [degree S.W, WithBot.unbotD_coe] at h
  change 0 ≤ value (-1) (⊤ : (S.slot t).obj.Cut) at h
  rw [value, ite_eq_right hn] at h
  norm_num at h

end PrimerDegree

theorem Conjectures.Bsd.ClosureShaPrimerTheory : (∀ [Conjectures.Bsd.NsaShaMega.TapeTheory] [Conjectures.Bsd.SeedC03.ShaFiniteness.FlagTheory.{1}] [Conjectures.Bsd.NsaShaMega.PriceTheory], Conjectures.Bsd.NsaShaMega.PrimerTheory) := by
  intro tape flags prices
  constructor
  intro E u d c
  exact (PrimerDegree.impossible c.S.toSquare).elim

end
