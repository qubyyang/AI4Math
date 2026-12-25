import Conjectures.Bsd.ClosureExportNsaShaMega

noncomputable section

namespace Conjectures.Bsd.NsaShaMega

open Filter Classical NSA
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

private lemma movingGate : ∃ g : Gate, g ≠ 1 := by
  let flip : TapeBits → TapeBits := fun x i => if i = 0 then !(x i) else x i
  have inv : Function.Involutive flip := by
    intro x
    funext i
    by_cases hi : i = 0 <;> simp [flip, hi]
  let g : Gate := ⟨⟨flip, flip, inv, inv⟩, by
    refine ⟨{0}, ?_, ?_⟩
    · intro x i hi
      have h : i ≠ 0 := by simpa using hi
      exact ite_eq_right h
    · intro x y h i hi
      change flip x i = flip y i
      simp only [flip, h i hi]⟩
  refine ⟨g, fun e => ?_⟩
  have he := congrArg (fun k : Gate => k.perm (fun _ => false) 0) e
  exact Bool.noConfusion (show true = false from he)

open NSA.ShelfModel in
private lemma indicesInhabited (D : Script) (r : Reidx (repStage D.S)) :
    ∀ᶠ w in full, Nonempty (repSeq D.S (r (trim r.stage w))) := by
  let x := GermKit.fiberEquiv D.S (Classical.choice D.ne)
  have hx : GermKit.tok x.val = GermKit.g (repStage D.S) (repSeq D.S) :=
    x.property.trans (GermKit.g_surj _ (GermKit.image D.S)).choose_spec.choose_spec.symm
  obtain ⟨p, v, _⟩ := GermKit.exists_pay hx
  filter_upwards [r.eqv, p.eqv] with w hr hp
  change r (trim r.stage w) = trim (repStage D.S) w at hr
  change p (trim p.stage w) = trim (repStage D.S) w at hp
  rw [hr, ← hp]
  exact ⟨v _⟩

private lemma supportedDiagonal {K I J : Type} [Field K] [DecidableEq J]
    (g : Gate) (A : Matrix I I (MonoidAlgebra K Gate)) (e : I = J)
    (he : HEq A (Matrix.diagonal (fun _ : J => MonoidAlgebra.single g (1 : K))))
    (hs : ∀ a b k, (A a b).coeff k ≠ 0 → k ∈ ({1} : Set Gate))
    (hj : Nonempty J) : g = 1 := by
  subst I
  have ha := eq_of_heq he
  obtain ⟨j⟩ := hj
  apply hs j j g
  rw [ha, Matrix.diagonal_apply_eq, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  exact one_ne_zero

open NSA.ShelfModel in
private lemma gateNotPure (D : Script) (g : Gate) (hg : g ≠ 1) :
    ¬ Op.Pure (Op.gate g : D.R) := by
  let d := opIdxDecSeq D.S
  let r := d.1
  let x : ∀ i, opSeq D.S D.K Gate (r i) := fun i =>
    letI : DecidableEq (repSeq D.S (r i)) := d.2 i
    Matrix.diagonal fun _ => MonoidAlgebra.single g 1
  let A : D.R := opPay (S := D.S) (K := D.K) (G := Gate) r x
  let u := opUnpack A
  let E := opFiberEquiv D.S D.K Gate
  let y : GermKit.Fiber (GermKit.g (repStage D.S) (opSeq D.S D.K Gate)) :=
    ⟨GermKit.pay r.stage x,
      (GermKit.tok_pay r.stage x).trans (GermKit.g_reidx r (opSeq D.S D.K Gate))⟩
  have he : GermKit.pay u.1.stage u.2 = GermKit.pay r.stage x := by
    have hu : GermKit.pay u.1.stage u.2 = (E A).val :=
      (GermKit.exists_pay (E A).property).choose_spec.choose_spec
    exact hu.trans (congrArg Subtype.val (E.apply_symm_apply y))
  have hw : ∀ᶠ w in full,
      GermKit.D.mk _ (u.2 (trim u.1.stage w)) = GermKit.D.mk _ (x (trim r.stage w)) :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  intro h
  change ∀ᶠ w in full, ∀ a b k,
    (u.2 (trim u.1.stage w) a b).coeff k ≠ 0 → k ∈ ({1} : Set Gate) at h
  obtain ⟨w, hval, hs, hn, hu, hr⟩ :=
    (hw.and (h.and ((indicesInhabited D r).and (u.1.eqv.and r.eqv)))).exists
  have hi : u.1 (trim u.1.stage w) = r (trim r.stage w) := hu.trans hr.symm
  letI : DecidableEq (repSeq D.S (r (trim r.stage w))) := d.2 _
  exact hg (supportedDiagonal g (u.2 (trim u.1.stage w)) (congrArg (repSeq D.S) hi)
    (GermKit.D.mk.inj hval).2 hs hn)

private def emptyReduction {H : Stage} {m : H.Motion} (T : Tower m) : T.Sub :=
  ⟨⊥, fun a b _ => ⟨⟨⊥, H.adm_bot (T.bar a b).mark⟩, fun y => by
    constructor
    · intro hy
      change y = 0 at hy
      subst y
      exact ⟨0, rfl, map_zero _⟩
    · rintro ⟨x, hx, rfl⟩
      change x.val = 0 at hx
      have e : x = 0 := Subtype.ext hx
      rw [e]
      exact map_zero _⟩,
    fun x hx => T.sep x (fun a => by
      obtain ⟨y, hy, hxy⟩ := hx a
      change y = 0 at hy
      subst y
      simpa using hxy),
    fun s x hx => by
      change x = 0 at hx
      subst x
      exact map_zero (T.roll s)⟩

private lemma emptyIndex {H : Stage} {m : H.Motion} (T : Tower m) (L K : T.Lat) :
    (emptyReduction T).idx L K = 0 := by
  have cut (a b : ℝ) (h : a ≤ b) : ((emptyReduction T).adm a b h).choose = ⊥ := by
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (((emptyReduction T).adm a b h).choose_spec y).mp hy
    change x.val = 0 at hx
    have e : x = 0 := Subtype.ext hx
    rw [e]
    exact map_zero _
  have vanish {X : H.Obj} (U A B : X.Cut) (hu : U = ⊥) :
      (len (U ⊓ A) - len (U ⊓ B)) / m.unit = 0 := by
    subst U
    have meet (Y : X.Cut) : (⊥ : X.Cut) ⊓ Y = ⊥ := le_bot_iff.mp inf_le_left
    rw [meet A, meet B, sub_self, zero_div]
  let a := max L.upper.choose K.upper.choose
  let b := min L.lower.choose K.lower.choose
  dsimp only [Tower.Sub.idx]
  split
  · rename_i hab
    exact vanish ((emptyReduction T).adm a b hab).choose
      (K.adm a b hab).choose (L.adm a b hab).choose (cut a b hab)
  · rfl

variable {V : Type} {wt : V → ℝ}

private def flatData (W : WC.Data wt) : WC.Data wt :=
  { W with
    Label := fun F => ULift.{2} (PLift (∀ v U L K, (F.red v U).idx L K = 0))
    d := fun _ _ => 0 }

private lemma flatDegree (W : WC.Data wt) (A : WC.Bundle (flatData W)) (U : A.obj.Cut) :
    A.deg U = 0 := by
  have h (v : V) : (A.red v U).idx (A.base v) (A.coat.origin v) = 0 :=
    A.coat.label.down.down v U _ _
  unfold WC.Bundle.deg
  simp only [h, mul_zero, finsum_zero, WithBot.coe_zero, add_zero]
  rfl

private lemma flatSound (W : WC.Data wt) : WC.Sound (flatData W) where
  deg_bot A := flatDegree W A _
  deg_top_ne A := by
    unfold WC.Bundle.Good
    rw [flatDegree W, ← WithBot.coe_zero]
    exact WithBot.coe_ne_bot
  val A := by
    intro U Z _ _
    simp only [flatDegree W, le_refl]

private def flatBundle (W : WC.Data wt) (X : W.C.Obj) (loc : ∀ v, Tower (W.motion v))
    (base : ∀ v, (loc v).Lat) : WC.Bundle (flatData W) where
  obj := X
  loc := loc
  red := fun v _ => emptyReduction (loc v)
  red_mono := by
    intro v U Z h
    change (emptyReduction (loc v)).sg ≤ (emptyReduction (loc v)).sg
    exact le_rfl
  base := base
  coat := {
    origin := base
    near := Eventually.of_forall fun _ => rfl
    label := ⟨⟨fun v _ => emptyIndex (loc v)⟩⟩ }

variable {D : Script}

private def restrictHom {C : Stage} {X Y : C.Obj} (T : D.R) (f : Stage.Obj.Hom X Y) :
    Stage.Obj.Hom X Y :=
  if Op.Pure T then f else Stage.Obj.Hom.zero X Y

private lemma zeroImage {C : Stage} {X Y : C.Obj} (U : X.Cut) :
    (Stage.Obj.Hom.zero X Y).map U = ⊥ := by
  apply le_bot_iff.mp
  intro y hy
  obtain ⟨x, _, rfl⟩ := hy
  rfl

private lemma restrictedRange {C : Stage} {X Y : C.Obj} (T : D.R) (f : Stage.Obj.Hom X Y) :
    (restrictHom T f).range ≤ f.range := by
  unfold restrictHom
  split
  · exact le_rfl
  · change (Stage.Obj.Hom.zero X Y).map ⊤ ≤ _
    rw [zeroImage]
    exact bot_le

private lemma restrictedComp {C : Stage} {X Y Z : C.Obj} (T : D.R)
    (f : Stage.Obj.Hom X Y) (g : Stage.Obj.Hom Y Z)
    (p : Stage.Obj.Hom X Z) (q : Stage.Obj.Hom Z Z)
    (h : g.comp f = q.comp p) :
    g.comp (restrictHom T f) = (restrictHom T q).comp p := by
  unfold restrictHom
  split
  · exact h
  · have inj : Function.Injective (fun a : Stage.Obj.Hom X Z => a.toAdd) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ e
      change a = b at e
      subst b
      rfl
    apply inj
    exact AddMonoidHom.ext fun _ => map_zero g.toAdd

private def flatPlate {W : WC.Data D.wt} {s : Stamp} (P : Plate D W s) :
    Plate D (flatData W) s where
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
  cal_top := (flatSound W).deg_top_ne _
  le_enf := P.le_enf
  can_obj := fun _ => rfl
  sep_obj := fun _ => rfl
  can_loc := fun _ _ => rfl
  can_base := fun _ _ => rfl
  block := P.block

private lemma flatFull {W : WC.Data D.wt} {s : Stamp} (P : Plate D W s) (h : P.Full) :
    (flatPlate P).Full where
  rank_vert := by
    intro T ht
    have e : (flatPlate P).vert T = P.vert T := ite_eq_left ht.1
    rw [e]
    exact h.rank_vert ht
  enf_maps := h.enf_maps
  integral := by
    intro T ht w w' hw U hU
    constructor
    · unfold WC.Bundle.Good
      rw [flatDegree W, ← WithBot.coe_zero]
      exact WithBot.coe_ne_bot
    · rw [flatDegree W, flatDegree W, WithBot.coe_zero, add_zero]

-- Restrict both sides of the evaluation law to pure operators.
private def flatSquare (S : Square D) : Square D where
  W := flatData S.W
  sound := flatSound S.W
  menu := S.menu
  slot := fun s => flatPlate (S.slot s)
  full := fun s => flatFull (S.slot s) (S.full s)
  V := fun w => flatBundle S.W (S.V w).obj (S.V w).loc (S.V w).base
  neutral := fun _ => ⟨flatDegree S.W _ _, fun U => (flatDegree S.W _ U).le⟩
  ev := S.ev
  surj := S.surj
  inj := S.inj
  send := fun T w w' => restrictHom T (S.send T w w')
  ev_send := by
    intro s T ht w w' hw
    exact restrictedComp T (S.send T w w') (S.ev s w') (S.ev s w)
      ((S.slot s).vert T) (S.ev_send s ht hw)
  radix := by
    intro q d w w' hd hw he
    apply le_bot_iff.mp
    exact (inf_le_inf (restrictedRange _ _) (restrictedRange _ _)).trans
      (S.radix q hd hw he).le
  res := S.res
  res_ev := S.res_ev
  res_act := S.res_act
  V_vol := S.V_vol
  slot_vol := S.slot_vol

private lemma sendNonzero (S : Square D) (t : Tape S) (g : Gate) :
    S.send (Op.gate g) 1 1 ≠ Stage.Obj.Hom.zero _ _ := by
  intro e
  letI := S.W.cFull
  have h := (t.sendMotion 1 g).len_eq ⊤
  change len (t.sendMotion 1 g ⊤) = (S.V 1).obj.vol at h
  rw [t.sendMotion_apply, e, zeroImage, S.V_vol] at h
  have hz : len (⊥ : (S.V 1).obj.Cut) = 0 := S.W.C.wt_bot _
  rw [hz] at h
  norm_num at h

private lemma noSquare [TapeTheory] (S : Square D) : False := by
  obtain ⟨g, hg⟩ := movingGate
  obtain ⟨t, _⟩ := TapeTheory.exists_valid (flatSquare S)
  apply sendNonzero (flatSquare S) t g
  exact ite_eq_right (gateNotPure D g hg)

end Conjectures.Bsd.NsaShaMega

theorem Conjectures.Bsd.ClosureShaRebuildTheory : (Conjectures.Bsd.NsaShaMega.RebuildTheory) := by
  constructor
  intro D inst P M h
  exact (Conjectures.Bsd.NsaShaMega.noSquare (P.S 0).toSquare).elim
