import Conjectures.Bsd.ClosureExportNsaShaMega

noncomputable section

open Conjectures.Bsd.NsaShaMega
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Filter Classical

namespace CrossSquare

section
open Conjectures.Bsd.NsaShaMega.NSA
open Conjectures.Bsd.NsaShaMega.NSA.ShelfModel

private lemma hasIndex (I : NSA.Obj.{0}) (h : Nonempty I.El) :
    ∀ᶠ w in full, Nonempty (repSeq I (trim (repStage I) w)) := by
  obtain ⟨x⟩ := h
  let d := GermKit.fiberEquiv I x
  have ht : GermKit.tok d.1 = GermKit.g (repStage I) (repSeq I) :=
    d.2.trans (GermKit.g_surj _ (GermKit.image I)).choose_spec.choose_spec.symm
  obtain ⟨r, y, _⟩ := GermKit.exists_pay ht
  filter_upwards [r.eqv] with w hw
  change r (trim r.stage w) = trim (repStage I) w at hw
  rw [← hw]
  exact ⟨y _⟩

private lemma unpackPay {I : NSA.Obj.{0}} {K : Type} [Field K]
    (A : Op I K Gate) :
    GermKit.pay (opUnpack A).1.stage (opUnpack A).2 = (opFiberEquiv I K Gate A).1 :=
  (GermKit.exists_pay (opFiberEquiv I K Gate A).2).choose_spec.choose_spec

private lemma diagSupport {K : Type} [Field K] {α β : Type}
    (A : Matrix α α (MonoidAlgebra K Gate)) (B : Matrix β β (MonoidAlgebra K Gate))
    (h : α = β) (e : GermKit.D.mk _ A = GermKit.D.mk _ B)
    (hs : ∀ i j g, (A i j).coeff g ≠ 0 → g ∈ ({1} : Set Gate))
    (b : β) (k : Gate) (hk : (B b b).coeff k ≠ 0) : k = 1 := by
  subst β
  have he : A = B := GermKit.dyn_inj e
  subst B
  exact hs b b k hk

private lemma pureGate (D : Script) (k : Gate) (hp : Op.Pure (Op.gate k : D.R)) :
    k = 1 := by
  let u := opIdxDecSeq D.S
  let f : ∀ i, opSeq D.S D.K Gate (u.1 i) := fun i =>
    letI : DecidableEq (repSeq D.S (u.1 i)) := u.2 i
    Matrix.diagonal fun _ => MonoidAlgebra.single k 1
  let A : D.R := opPay u.1 f
  let a := opUnpack A
  have he : GermKit.pay a.1.stage a.2 = GermKit.pay u.1.stage f := by
    refine (unpackPay A).trans ?_
    exact congrArg Subtype.val ((opFiberEquiv D.S D.K Gate).apply_symm_apply
      ⟨GermKit.pay u.1.stage f, (GermKit.tok_pay u.1.stage f).trans
        (GermKit.g_reidx u.1 (opSeq D.S D.K Gate))⟩)
  have heq : ∀ᶠ w in full,
      GermKit.D.mk _ (a.2 (trim a.1.stage w)) = GermKit.D.mk _ (f (trim u.1.stage w)) :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  have hs : ∀ᶠ w in full, ∀ i j g,
      (a.2 (trim a.1.stage w) i j).coeff g ≠ 0 → g ∈ ({1} : Set Gate) := hp
  obtain ⟨w, hw, ha, hu, hn, hh⟩ :=
    (heq.and (a.1.eqv.and (u.1.eqv.and ((hasIndex D.S D.ne).and hs)))).exists
  have hα : repSeq D.S (a.1 (trim a.1.stage w)) = repSeq D.S (u.1 (trim u.1.stage w)) :=
    congrArg (repSeq D.S) (ha.trans hu.symm)
  have hb : Nonempty (repSeq D.S (u.1 (trim u.1.stage w))) := by
    change u.1 (trim u.1.stage w) = trim (repStage D.S) w at hu
    rwa [hu]
  let b := Classical.choice hb
  refine diagSupport (a.2 (trim a.1.stage w)) (f (trim u.1.stage w)) hα hw hh b k ?_
  letI : DecidableEq (repSeq D.S (u.1 (trim u.1.stage w))) := u.2 _
  change ((Matrix.diagonal (fun _ => MonoidAlgebra.single k (1 : D.K))) b b).coeff k ≠ 0
  rw [Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  exact one_ne_zero

end

private lemma otherGate : ∃ k : Gate, k ≠ 1 := by
  let f : TapeBits → TapeBits := fun w i => if i = 0 then !(w i) else w i
  have hf : Function.Involutive f := by
    intro w
    funext i
    by_cases h : i = 0 <;> simp [f, h]
  have hb : Based f (({0} : Finset ℕ) : Set ℕ) := by
    constructor
    · intro w i hi
      exact if_neg (show i ≠ 0 by simpa using hi)
    · intro x y h i hi
      simp only [f, h i hi]
  refine ⟨⟨⟨f, f, hf, hf⟩, ⟨{0}, hb⟩⟩, ?_⟩
  intro h
  have e := congrArg (fun g : Gate => g (fun _ => false) 0) h
  change true = false at e
  contradiction

section
variable {H : Stage} {M : H.Motion}

private def nullSub (T : Tower M) : T.Sub :=
  ⟨⊥, fun a b _ => ⟨⟨⊥, H.adm_bot (T.bar a b).mark⟩, fun y => by
    constructor
    · intro hy
      change y = 0 at hy
      subst y
      exact ⟨0, rfl, map_zero _⟩
    · rintro ⟨x, hx, rfl⟩
      change x.val = 0 at hx
      have : x = 0 := Subtype.ext hx
      subst x
      exact map_zero _⟩,
    fun x hx => T.sep x (fun a => by
      obtain ⟨y, hy, hxy⟩ := hx a
      change y = 0 at hy
      subst y
      simpa using hxy),
    fun s x hx => by
      change x = 0 at hx
      subst x
      change T.roll s 0 = 0
      exact map_zero _⟩

private lemma nullWindow (T : Tower M) (a b : ℝ) (h : a ≤ b) :
    ((nullSub T).adm a b h).choose = ⊥ := by
  apply le_antisymm _ bot_le
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (((nullSub T).adm a b h).choose_spec y).mp hy
  change x.val = 0 at hx
  have : x = 0 := Subtype.ext hx
  subst x
  exact map_zero _

private lemma nullLengths {X : H.Obj} {U : X.Cut} (hu : U = ⊥)
    (A B : X.Cut) (c : ℝ) :
    (len (U ⊓ A) - len (U ⊓ B)) / c = 0 := by
  subst U
  rw [bot_inf_eq, bot_inf_eq, sub_self, zero_div]

private lemma nullIndex (T : Tower M) (L K : T.Lat) :
    (nullSub T).idx L K = 0 := by
  let a := max L.upper.choose K.upper.choose
  let b := min L.lower.choose K.lower.choose
  change (if h : a ≤ b then
    (len (((nullSub T).adm a b h).choose ⊓ (K.adm a b h).choose) -
      len (((nullSub T).adm a b h).choose ⊓ (L.adm a b h).choose)) / M.unit
    else 0) = 0
  split
  · next h =>
      exact nullLengths (nullWindow T a b h) (K.adm a b h).choose (L.adm a b h).choose M.unit
  · rfl

end

section
variable {V : Type} {wt : V → ℝ} (W : WC.Data wt)

private def flatData : WC.Data wt :=
  { W with
    Label := fun F => ULift.{2} (PLift (∀ v U L K, (F.red v U).idx L K = 0))
    d := fun {_} _ _ => 0 }

private def flatBundle (X : W.C.Obj) (loc : ∀ v, Tower (W.motion v))
    (L : ∀ v, (loc v).Lat) : WC.Bundle (flatData W) :=
  ⟨⟨⟨X, loc, fun v _ => nullSub (loc v), fun _ _ _ _ => by
      intro x hx
      exact hx⟩, L⟩,
    ⟨L, Eventually.of_forall (fun _ => rfl), ⟨⟨fun v _ => nullIndex (loc v)⟩⟩⟩⟩

private lemma flatDeg (A : WC.Bundle (flatData W)) (U : A.obj.Cut) : A.deg U = 0 := by
  have hz : (fun v => wt v * (A.red v U).idx (A.base v) (A.coat.origin v)) =
      fun _ : V => (0 : ℝ) := by
    funext v
    have hi : (A.red v U).idx (A.base v) (A.coat.origin v) = 0 :=
      A.coat.label.down.down v U (A.base v) (A.coat.origin v)
    exact (congrArg (fun x : ℝ => wt v * x) hi).trans (mul_zero _)
  unfold WC.Bundle.deg
  rw [hz]
  change (0 : WithBot ℝ) + ↑(∑ᶠ _ : V, (0 : ℝ)) = 0
  simp

private lemma flatGood (A : WC.Bundle (flatData W)) (U : A.obj.Cut) : A.Good U := by
  rw [WC.Bundle.Good, flatDeg]
  simp

private lemma flatSound : WC.Sound (flatData W) where
  deg_bot A := flatDeg W A _
  deg_top_ne A := flatGood W A _
  val := by
    intro A U V' _ _
    rw [flatDeg, flatDeg, flatDeg, flatDeg]

end

section
variable {D : Script} {C : Stage} {X Y Z : C.Obj}

private def restrictHom (T : D.R) (f : Stage.Obj.Hom X Y) : Stage.Obj.Hom X Y :=
  if Op.Pure T then f else Stage.Obj.Hom.zero X Y

private lemma restrictRange (T : D.R) (f : Stage.Obj.Hom X Y) :
    (restrictHom T f).range ≤ f.range := by
  unfold restrictHom
  split
  · exact le_rfl
  · rintro y ⟨x, _, rfl⟩
    exact ⟨0, (⊤ : AddSubgroup X).zero_mem, map_zero f.toAdd⟩

private lemma restrictComm (T : D.R) (e : Stage.Obj.Hom X Z) (e' : Stage.Obj.Hom Y Z)
    (f : Stage.Obj.Hom X Y) (g : Stage.Obj.Hom Z Z) (h : e'.comp f = g.comp e) :
    e'.comp (restrictHom T f) = (restrictHom T g).comp e := by
  by_cases ht : Op.Pure T
  · simpa only [restrictHom, if_pos ht] using h
  simp only [restrictHom, if_neg ht]
  have extHom : ∀ a b : Stage.Obj.Hom X Z, a.toAdd = b.toAdd → a = b := by
    rintro ⟨a, _⟩ ⟨b, _⟩ (h : a = b)
    subst b
    rfl
  apply extHom
  apply AddMonoidHom.ext
  intro x
  exact map_zero e'.toAdd

variable {W : WC.Data D.wt} {s : Stamp}

private def flatPlate (P : Plate D W s) : Plate D (flatData W) s where
  obj := P.obj
  loc := P.loc
  red := P.red
  red_mono := P.red_mono
  base := P.base
  enf := P.enf
  enf_fin := P.enf_fin
  can := fun _ => flatBundle W P.obj P.loc P.base
  sep := fun _ => flatBundle W P.obj P.loc P.base
  act := P.act
  vert := fun T => restrictHom T (P.vert T)
  hot := P.hot
  pr := P.pr
  cal_top := flatGood W _ _
  le_enf := P.le_enf
  can_obj := fun _ => rfl
  sep_obj := fun _ => rfl
  can_loc := fun _ _ => rfl
  can_base := fun _ _ => rfl
  block := P.block

private lemma flatFull (P : Plate D W s) (h : P.Full) : (flatPlate P).Full where
  rank_vert := by
    intro T ht
    change len (restrictHom T (P.vert T)).range = P.obj.vol * Op.rank T
    rw [restrictHom, if_pos ht.1]
    exact h.rank_vert ht
  enf_maps := h.enf_maps
  integral := by
    intro T _ w w' _ U _
    refine ⟨flatGood W _ _, ?_⟩
    rw [flatDeg, flatDeg]
    simp

private def restricted (S : Square D) : Square D where
  W := flatData S.W
  sound := flatSound S.W
  menu := S.menu
  slot := fun s => flatPlate (S.slot s)
  full := fun s => flatFull _ (S.full s)
  V := fun w => flatBundle S.W (S.V w).obj (S.V w).loc (S.V w).base
  neutral := fun _ => ⟨flatDeg S.W _ _, fun U => (flatDeg S.W _ U).le⟩
  ev := S.ev
  surj := S.surj
  inj := S.inj
  send := fun T w w' => restrictHom T (S.send T w w')
  ev_send := by
    intro s T hT w w' hw
    exact restrictComm T (S.ev s w) (S.ev s w') (S.send T w w') ((S.slot s).vert T)
      (S.ev_send s hT hw)
  radix := by
    intro q d w w' hd hw he
    apply le_antisymm _ bot_le
    exact (inf_le_inf (restrictRange _ _) (restrictRange _ _)).trans (S.radix q hd hw he).le
  res := S.res
  res_ev := S.res_ev
  res_act := S.res_act
  V_vol := S.V_vol
  slot_vol := S.slot_vol

private lemma mapZeroTop (A : C.Obj) :
    (Stage.Obj.Hom.zero A A).map ⊤ = ⊥ := by
  apply le_antisymm _ bot_le
  rintro y ⟨x, _, rfl⟩
  rfl

private lemma positiveSend (S : Square D) (t : Tape S) (k : Gate)
    (h : S.send (Op.gate k) 1 1 = Stage.Obj.Hom.zero _ _) : False := by
  letI := S.W.cFull
  have he := (t.sendMotion 1 k).len_eq ⊤
  change len (t.sendMotion 1 k ⊤) = (S.V 1).obj.vol at he
  rw [t.sendMotion_apply, h, mapZeroTop, S.V_vol, max_eq_left zero_le_one] at he
  have hz : len (⊥ : (S.V 1).obj.Cut) = 0 := S.W.C.wt_bot _
  exact zero_ne_one (hz.symm.trans he)

lemma impossible [TapeTheory] (S : Square D) : False := by
  obtain ⟨k, hk⟩ := otherGate
  have hn : ¬ Op.Pure (Op.gate k : D.R) := fun h => hk (pureGate D k h)
  obtain ⟨t, _⟩ := TapeTheory.exists_valid (restricted S)
  apply positiveSend (restricted S) t k
  change restrictHom (Op.gate k : D.R) (S.send (Op.gate k) 1 1) = _
  exact if_neg hn

end
end CrossSquare

theorem Conjectures.Bsd.ClosureShaCrossTheory : (∀ [Conjectures.Bsd.NsaShaMega.TapeTheory] [Conjectures.Bsd.SeedC03.ShaFiniteness.FlagTheory.{1}], Conjectures.Bsd.NsaShaMega.CrossTheory) := by
  intro _ _
  constructor
  intro D S
  exact (CrossSquare.impossible S.toSquare).elim
