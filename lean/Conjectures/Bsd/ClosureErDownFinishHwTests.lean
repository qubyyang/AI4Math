import Conjectures.Bsd.ClosureExportErUpperMegaA

open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.NSA Conjectures.Bsd.ErUpperMegaA.Square
open Filter

theorem Conjectures.Bsd.ClosureErDownFinishHwTests : (Conjectures.Bsd.ErUpperMegaA.Targets.DownFinishToHwTests) := by
  intro _ _ _ _ _ producer _ _ _ _ _ _ _ e
  exfalso
  have hc : hyVal (hcard (fixed Unit)) = (Germ.const 1 : Germ ShelfModel.full ℕ) := by
    change ((hyEquivG ℕ) ((hyEquivG ℕ).symm
      (GermKit.G.map Nat.card (GermKit.image (fixed Unit))))).1 = _
    rw [(hyEquivG ℕ).apply_symm_apply]
    change Germ.const (Nat.card Unit) = (Germ.const 1 : Germ ShelfModel.full ℕ)
    simp [Nat.card_eq_fintype_card]
  haveI test : Testable (fixed Unit) := by
    constructor
    · exact congrArg (fun P : Prop => (Germ.const P : Germ ShelfModel.full Prop))
        (eq_true (inferInstance : Finite Unit))
    · refine ⟨0, ?_⟩
      unfold underN hyRel2
      rw [hc]
      generalize hyVal horizonN = y
      refine Germ.inductionOn y ?_
      intro f
      change (↑(fun w : ShelfModel.World => (1 : ℕ) ≤ f w ^ (0 : ℕ)) :
        Germ ShelfModel.full Prop) = Germ.const True
      simp [Germ.const]
  let G : Scale := ⟨Quotient.mk scaleSetoid 2, belowHorizon_two⟩
  have hG : 0 < G.v := by
    unfold Scale.v
    split
    · norm_num
    · exact lt_of_lt_of_le (by norm_num : (0 : HReal) < 2) (le_max_left _ _)
  let κ : HX.Sig G := ⟨fixed Unit, 1, one_pos⟩
  let space : Prop → HX.SpaceObj G κ := fun B => {
    Carrier := fixed Unit
    dim := 0
    dim_nonneg := le_rfl
    volumeUnit := 0
    mass := 0
    Sub := Unit
    Flag := Unit
    Aut := Unit
    cut := fun _ _ => ()
    subDim := fun _ => 0
    subLe := fun _ _ => True
    subInf := fun _ _ => ()
    subTop := ()
    subBot := ()
    subDelta := fun _ _ => 0
    subLeak := fun _ _ => 0
    box := fun _ _ => B
    nd := fun _ _ => 0
    npair := fun _ _ => 0
    ntail := fun _ _ _ => 0
    ntr := fun _ => 0
    nudged := fun _ _ _ => True
    fits := fun _ _ => True
    scaleFlag := fun _ _ => ()
    addFlag := fun _ _ => ()
    segFlag := fun _ _ _ => ()
    moveAut := fun _ _ => ()
    zeroFlag := ()
    unitPt := fun _ => (0, 0) }
  let C : Curve G κ κ := {
    RoofH := G
    RoofH_pos := hG
    pays := fixed Unit
    Bundle := fun _ _ => Unit
    bundleHeight := fun {_ _} _ _ => 0
    bundlePair := fun {_ _} _ => ()
    bundleD := fun {_ _} _ _ => 0
    bundleSpec := fun {_ _} _ _ _ _ _ => True
    bundleRefund := fun {_ _} _ _ _ _ _ => 0
    graded := True
    compact := True }
  -- Ready only checks a slot box, whereas Dawn also requires section boxes.
  let s : Station := {
    G := G
    u := G
    d := G
    r := G
    κ := κ
    κH := κ
    X := fun _ => space True
    Vsec := fun _ => space False
    Hobj := fun _ => space True
    curve := C
    n := 1
    q := ⟨2, by norm_num, 0⟩
    dg := 0
    primes := fixed Unit
    Has := fun _ => True
    Ram := fun _ => False
    diff := fun _ => 0
    price := fun _ => 0
    scalar := fun _ => 0
    fare := fun _ _ => 0
    ht := fun _ => 0
    rad := fun _ => ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩
    slotBundle := fun _ _ _ => ()
    secBundle := fun _ => ()
    ver := fun _ _ => ⟨fun _ => ()⟩
    ev := fun _ _ => ⟨fun _ => ()⟩
    vx := fun _ _ _ => ⟨fun _ => ()⟩
    res := fun _ _ => ⟨fun _ => ()⟩
    Stable := fun _ _ _ => True
    ScalarStable := fun _ _ _ => True
    Live := fun _ => True
    Pairing := fun _ _ _ _ => True
    Budget := fun {_ _} _ _ _ _ _ => True
    moveAut := fun {_} _ _ => ()
    tax := fun _ => 0
    solvent := True
    pocket := True
    warm := True
    gridAction := True }
  have hs : hlog (hnatToReal (hcard (fixed Unit))) = std (Real.log ((1 : ℕ) : ℝ)) := by
    apply hyVal_injective
    rw [hlog, hnatToReal, hyVal_lift1, hyVal_lift1, hc, hyVal_std]
    rfl
  let filing : Filing := {
    E := e
    effective := True
    Spect := fixed Unit
    even := True
    spect_mod := by rw [hs]; exact ScaleSeq.gS.mod_std _
    K0 := 1
    bound_K0 := ⟨le_rfl, 0, by simp⟩
    params := s }
  let z : Archive := ⟨filing, s, s, s, hG, True⟩
  let X : (fixed Unit).El → (z.main.X VF.hiSlot).Flag := fun _ => ()
  obtain ⟨o, ho⟩ := @VF.Producer.run producer z (fixed Unit) test X
  have ready : VF.Ready z (X (std ())) := ⟨True.intro, fun _ => True.intro⟩
  exact (ho (std ()) ready).toDawn.onK 0
