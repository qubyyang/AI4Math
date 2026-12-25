import Mathlib
import Conjectures.Bsd.ClosureShaFaithfulV3

noncomputable section

open Conjectures.Bsd.ShaFaithfulV3
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Classical

namespace CrossSquare

private def restrictDeg {C : Stage} {X : C.Obj} (U : X.Cut) (z : WithBot ℝ)
    (b : Bool) : WithBot ℝ :=
  match b with
  | false => z
  | true => if U = ⊥ ∨ U = ⊤ then z else ⊥

private theorem restrict_add {C : Stage} {X : C.Obj} (U : X.Cut) (z r : WithBot ℝ)
    (b : Bool) : restrictDeg U z b + r = restrictDeg U (z + r) b := by
  cases b with
  | false => rfl
  | true =>
    by_cases h : U = ⊥ ∨ U = ⊤ <;> simp [restrictDeg, h]

private theorem restrict_endpoint {C : Stage} {X : C.Obj} {U : X.Cut}
    (hu : U = ⊥ ∨ U = ⊤) (z : WithBot ℝ) (b : Bool) :
    restrictDeg U z b = z := by
  cases b <;> simp [restrictDeg, hu]

section Labels

variable {I : Type} {wt : I → ℝ} (W : WC.Data wt)

private def tagged : WC.Data wt :=
  { W with
    Label := fun F => W.Label F × Bool
    d := fun {F} l U => restrictDeg U (W.d (F := F) l.1 U) l.2 }

private def tag (A : WC.Bundle W) (b : Bool) : WC.Bundle (tagged W) :=
  ⟨⟨A.toSkin, A.base⟩, ⟨A.coat.origin, A.coat.near, (A.coat.label, b)⟩⟩

private def eraseTag (A : WC.Bundle (tagged W)) : WC.Bundle W :=
  ⟨⟨A.toSkin, A.base⟩, ⟨A.coat.origin, A.coat.near, A.coat.label.1⟩⟩

private theorem degree (A : WC.Bundle (tagged W)) (U : A.obj.Cut) :
    A.deg U = restrictDeg U ((eraseTag W A).deg U) A.coat.label.2 := by
  unfold WC.Bundle.deg
  exact restrict_add U (W.d A.coat.label.1 U)
    (↑(∑ᶠ v, wt v * (A.red v U).idx (A.base v) (A.coat.origin v))) A.coat.label.2

private theorem endpoint_degree (A : WC.Bundle (tagged W)) (U : A.obj.Cut)
    (hu : U = ⊥ ∨ U = ⊤) : A.deg U = (eraseTag W A).deg U :=
  (degree W A U).trans (restrict_endpoint hu _ _)

private theorem endpoints (A : WC.Bundle (tagged W)) (hb : A.coat.label.2 = true)
    {U : A.obj.Cut} (hu : A.Good U) : U = ⊥ ∨ U = ⊤ := by
  by_contra h
  apply hu
  rw [degree W A, hb]
  simp [restrictDeg, h]

private theorem tagged_sound (h : WC.Sound W) : WC.Sound (tagged W) where
  deg_bot A :=
    (endpoint_degree W A ⊥ (Or.inl rfl)).trans (h.deg_bot (eraseTag W A))
  deg_top_ne A := by
    intro he
    exact h.deg_top_ne (eraseTag W A)
      ((endpoint_degree W A ⊤ (Or.inr rfl)).symm.trans he)
  val A := by
    intro U V hu hv
    cases hb : A.coat.label.2 with
    | false =>
      have he (X : A.obj.Cut) : A.deg X = (eraseTag W A).deg X := by
        rw [degree W A, hb]
        rfl
      unfold WC.Bundle.Good at hu hv
      rw [he U] at hu
      rw [he V] at hv
      rw [he _, he _, he U, he V]
      exact h.val (eraseTag W A) hu hv
    | true =>
      rcases endpoints W A hb hu with rfl | rfl
      · rw [bot_inf_eq, bot_sup_eq]
      · rw [top_inf_eq, top_sup_eq, add_comm]

private theorem tagged_neutral (A : WC.Bundle W) (ha : A.Semistable) :
    (tag W A true).Semistable where
  top := (endpoint_degree W (tag W A true) ⊤ (Or.inr rfl)).trans ha.top
  le U := by
    rw [degree W (tag W A true)]
    change restrictDeg U (A.deg U) true ≤ 0
    by_cases hu : U = ⊥ ∨ U = ⊤
    · simpa [restrictDeg, hu] using ha.le U
    · simp [restrictDeg, hu]

end Labels

variable {D : Script}

private def taggedPlate {W : WC.Data D.wt} {s : Stamp} (P : Plate D W s) :
    Plate D (tagged W) s where
  obj := P.obj
  loc := P.loc
  red := P.red
  red_mono := P.red_mono
  base := P.base
  enf := P.enf
  enf_fin := P.enf_fin
  can w := tag W (P.can w) false
  sep w := tag W (P.sep w) false
  act := P.act
  vert := P.vert
  hot := P.hot
  pr := P.pr
  cal_top := P.cal_top
  le_enf := P.le_enf
  can_obj := P.can_obj
  sep_obj := P.sep_obj
  can_loc := P.can_loc
  can_base := P.can_base
  block := P.block

private def taggedSquare (S : Square D) : Square D where
  W := tagged S.W
  sound := tagged_sound S.W S.sound
  menu := S.menu
  slot s := taggedPlate (S.slot s)
  full s :=
    { rank_vert := (S.full s).rank_vert
      enf_maps := (S.full s).enf_maps
      integral := (S.full s).integral }
  V w := tag S.W (S.V w) true
  neutral w := tagged_neutral S.W (S.V w) (S.neutral w)
  ev := S.ev
  surj := S.surj
  inj := S.inj
  send := S.send
  ev_send := S.ev_send
  radix := S.radix
  res := S.res
  res_ev := S.res_ev
  res_act := S.res_act
  V_vol := S.V_vol
  slot_vol := S.slot_vol

private theorem image_len {C : Stage} {X Y : C.Obj} (f : Stage.Obj.Hom X Y)
    (hk : f.ker = ⊥) : len (f.map ⊤) = X.vol := by
  obtain ⟨_, _, G, hG⟩ := f.isHom
  let W : AddSubgroup (X.α × Y.α) := G.sg
  have hw : C.adm (C.mp X.mark Y.mark) W := G.adm
  have hfst : W.map (AddMonoidHom.fst X Y) = ⊤ := by
    apply top_unique
    intro x _
    exact ⟨(x, f x), (hG (x, f x)).mpr rfl, rfl⟩
  have hsnd : W.map (AddMonoidHom.snd X Y) = (f.map ⊤).sg := by
    ext y
    constructor
    · rintro ⟨⟨x, z⟩, hz, rfl⟩
      exact ⟨x, trivial, ((hG (x, z)).mp hz).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨(x, f x), (hG (x, f x)).mpr rfl, rfl⟩
  have kfst : W ⊓ (AddMonoidHom.fst X Y).ker = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro p hp
    have hx : p.1 = 0 := hp.2
    have hy : p.2 = f p.1 := (hG p).mp hp.1
    have hz : p.2 = 0 := by rw [hy, hx, map_zero]
    exact Prod.ext hx hz
  have ksnd : W ⊓ (AddMonoidHom.snd X Y).ker = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro p hp
    have hy : p.2 = 0 := hp.2
    have hx : p.1 ∈ f.ker.sg := ((hG p).mp hp.1).symm.trans hy
    rw [hk] at hx
    exact Prod.ext hx hy
  have h₁ := C.wt_map (C.wfst X.mark Y.mark) hw
  have h₂ := C.wt_map (C.wsnd X.mark Y.mark) hw
  rw [hfst, kfst, C.wt_bot, add_zero] at h₁
  rw [hsnd, ksnd, C.wt_bot, add_zero] at h₂
  exact h₂.trans h₁.symm

private theorem zero_range {C : Stage} [C.Full] {X Y : C.Obj}
    (f : Stage.Obj.Hom X Y) (hx : X.vol = 0) : f.range = ⊥ := by
  have ht : (⊤ : X.Cut) = ⊥ := len_eq_zero.mp hx
  change f.map ⊤ = ⊥
  rw [ht]
  apply Stage.Obj.Cut.sg_injective
  change (⊥ : AddSubgroup X).map f.toAdd = ⊥
  simp

private theorem digit_image (S : Square D) (t : Tape S) [t.Digits] (q : Nat.Primes) :
    len ((t.digit q 2 1).map ⊤) = 1 := by
  letI := S.W.cFull
  have hk : (t.digit q 2 1).ker = ⊥ := by
    rw [Tape.Digits.digit_ker (t := t) q (d := 2) (by norm_num) 1]
    apply zero_range
    exact (S.V_vol (1 - 2)).trans (by norm_num)
  exact (image_len _ hk).trans ((S.V_vol 1).trans (by norm_num))

private theorem noSquare [TapeTheory] (S : Square D) : False := by
  let T := taggedSquare S
  obtain ⟨t, ht⟩ := TapeTheory.exists_valid T
  letI : t.Digits := ht.toDigits
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  let U : (T.V 2).obj.Cut := (t.digit q 2 1).map ⊤
  have hg : (T.V 2).Good U :=
    (Tape.Digits.digit_integral (t := t) q 2 1 ⊤ (T.sound.deg_top_ne _)).1
  have hl : len U = 1 := digit_image T t q
  have he : U = ⊥ ∨ U = ⊤ :=
    endpoints S.W (tag S.W (S.V 2) true) rfl (U := U) hg
  rcases he with hb | hu
  · rw [hb] at hl
    have hz : len (⊥ : (T.V 2).obj.Cut) = 0 := T.W.C.wt_bot (T.V 2).obj.mark
    exact zero_ne_one (hz.symm.trans hl)
  · rw [hu] at hl
    have h : max (2 : ℝ) 0 = 1 := (T.V_vol 2).symm.trans hl
    norm_num at h

end CrossSquare

theorem Conjectures.Bsd.ShaV3CrossTheory : ([Conjectures.Bsd.ShaFaithfulV3.TapeTheory] → Conjectures.Bsd.ShaFaithfulV3.CrossTheory) := by
  intro h
  constructor
  intro D S p R s q hne d P hd hP
  exact (CrossSquare.noSquare S.toSquare).elim
