import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1

open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.PatchUpperBalletAirV4.NSA
open Conjectures.Bsd.PatchUpperBalletAirV4.BalletV4

theorem Conjectures.Bsd.UpperSsBalletPerfV4 : (Conjectures.Bsd.UpperSweetSpotV1.SweetBalletPerfV4) := by
  classical
  intro runs m _ K hK
  refine ⟨1, le_rfl, ?_⟩
  intro G κC κH C V V' d q ε p z a floor packs angle _
  exfalso
  -- The universal run hypothesis includes a stationary play with a distant vote.
  have tiny : Much 2 (0 : HReal) 1 := by
    rintro ⟨n, hn⟩
    rw [abs_zero, mul_zero, abs_one] at hn
    exact (not_le_of_gt (zero_lt_one : (0 : HReal) < 1)) hn
  have std_nn (x : ℝ) (hx : 0 ≤ x) : (0 : HReal) ≤ std x :=
    Filter.Germ.coe_le.mpr (Filter.Eventually.of_forall fun _ => hx)
  have delta_nn : 0 ≤ deltaV4 q d := by
    unfold deltaV4
    positivity
  have k_nn : 0 ≤ K := zero_le_one.trans hK
  have lower (x y : HReal) (hx : 0 ≤ x) (h : AlmostLE 2 x y) :
      AlmostLE 2 0 y := by
    rintro ⟨n, hn⟩
    apply h
    refine ⟨n, hn.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_sub hx le_rfl) le_rfl
  let dist : Bool → Bool → G.R := fun f g => if f = g then 0 else 1
  have hd (f g : Bool) : (dist f g).val = if f = g then (0 : HReal) else 1 := by
    unfold dist
    split <;> rfl
  let W : SpaceObjV4 G κC := {
    Carrier := V.Carrier
    dim := max 0 (resV4 G G.v⁻¹)
    dim_nonneg := le_max_left _ _
    volumeUnit := 0
    mass := 0
    Sub := Unit
    Flag := Bool
    Aut := Unit
    cut := fun _ _ => ()
    subDim := fun _ => 0
    subLe := fun _ _ => True
    subInf := fun _ _ => ()
    subTop := ()
    subBot := ()
    subDelta := fun _ _ => 0
    subLeak := fun _ _ => 0
    box := fun _ _ => True
    nd := dist
    npair := fun _ _ => 0
    ntail := fun _ _ _ => 0
    ntr := fun _ => 0
    fits := fun _ _ => True
    scaleFlag := fun t f => if f then (if t = 1 then true else false) else false
    addFlag := fun f g => f || g
    segFlag := fun f _ _ => f
    moveAut := fun _ f => f
    autOne := ()
    autMul := fun _ _ => ()
    autInv := fun _ => ()
    zeroFlag := false
    unitPt := fun _ => (0, 0)
    zero_box := fun _ _ => trivial
    box_mono := fun _ _ _ _ _ => trivial
    nd_nonneg := by
      intro f g
      rw [hd]
      split <;> simp
    nd_self := fun f => by simp [hd]
    nd_eq_zero := by
      intro f g h
      by_contra hne
      rw [hd, ite_eq_right hne] at h
      exact one_ne_zero h
    nd_symm := by
      intro f g
      rw [hd, hd]
      cases f <;> cases g <;> simp
    nd_triangle := by
      intro f g h
      rw [hd, hd, hd]
      cases f <;> cases g <;> cases h <;> norm_num
    moveAut_one := fun _ => rfl
    moveAut_mul := fun _ _ _ => rfl
    moveAut_inv_left := fun _ _ => rfl
    moveAut_inv_right := fun _ _ => rfl
    moveAut_nd := fun _ _ _ => rfl
    addFlag_zero := by intro f; cases f <;> rfl
    zero_addFlag := by intro f; cases f <;> rfl
    addFlag_assoc := by intro f g h; cases f <;> cases g <;> cases h <;> rfl
    scaleFlag_one := by intro f; cases f <;> simp
    scaleFlag_zero := by intro f; cases f <;> simp
    segFlag_self := fun _ _ => rfl
    subDim_nonneg := fun _ => le_rfl
    subDim_bot := rfl
    subLe_refl := fun _ => trivial
    subLe_trans := fun _ _ _ _ _ => trivial
    subLe_antisymm := fun _ _ _ _ => Subsingleton.elim _ _
    subBot_le := fun _ => trivial
    le_subTop := fun _ => trivial
    cut_antitone := fun _ _ _ _ => trivial
  }
  let b : PlayV4 d q ε W := {
    P := false
    y := ⟨false, fun _ => false⟩
    x := ⟨false, fun _ => false⟩
    M := fun _ => ()
    vote := fun _ => true
    sorted := fun _ _ => (false, false)
    setting := fun _ _ _ _ => False
    shake := fun _ _ => (false, false)
    dip := fun _ _ _ _ => (false, false)
    rampAmt := fun _ => 0
    dip_cancel := fun _ _ _ _ => rfl
  }
  have bp : b.Packs z :=
    ⟨trivial, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => tiny, fun _ _ => tiny, packs.z_pos⟩
  have ba : b.Angle K := by
    constructor
    · refine ⟨0, le_rfl, k_nn, ?_⟩
      intro u v _ _
      change AlmostEq 2 (0 : HReal) ((G.ofReal (0 * deltaV4 q d)).val *
        (resV4 G |u - v|).val)
      rw [zero_mul]
      change Much 2 ((0 : HReal) - 0 * (resV4 G |u - v|).val) 1
      rw [zero_mul, sub_zero]
      exact tiny
    · intro s c _ hc
      have ht := std_nn (deltaV4 q d * (K / (1 + c) ^ 2)) (by positivity)
      exact ⟨ht, ht⟩
    · intro u v hu hv
      exact lower _ _ (V.nd_nonneg (p.X u) (p.X v)) (angle.lipschitz u v hu hv)
    · intro j _
      change (0 : HReal) ^ 2 - 0 ^ 2 ≤ std (K * deltaV4 q d ^ 2)
      rw [sub_self]
      exact std_nn _ (by positivity)
  have wide : (resV4 G G.v⁻¹).val ≤ W.dim.val :=
    show resV4 G G.v⁻¹ ≤ max 0 (resV4 G G.v⁻¹) from le_max_right _ _
  have fit : FitV4 b z K := ⟨floor.small, floor.large, wide, bp, ba, hK⟩
  obtain ⟨S, hs⟩ := runs b fit
  let r : RunIdxV4 d := ⟨0, d.pos⟩
  let Z := (prodObjV4 W W).zeroFlag
  have gate : b.Gate (r.val + 1) Z := by
    constructor
    · exact (prodObjV4 W W).zero_box 4 (by norm_num)
    · intro D
      change AlmostLE 2 ((prodObjV4 W W).npair Z Z).val ((prodObjV4 W W).npair Z Z).val
      unfold AlmostLE
      rw [sub_self, max_self]
      exact tiny
    · intro k D X Y h
      exact False.elim h
  let reach : ℝ → (prodObjV4 W W).Flag → Prop := fun _ X => X.1 = false
  have start : ∃ X, reach 0 X ∧ SpanV4 (prodObjV4 W W) X (openingV4 b S r) 0 :=
    ⟨openingV4 b S r, rfl, ((prodObjV4 W W).nd_self _).le⟩
  have step : ∀ t h : ℝ, 0 ≤ t → 0 < h → t + h ≤ q.C →
      ∀ X, reach t X → reach (t + h) (b.tick r Z t h X) := by
    intro t h _ _ _ X hx
    change Bool × Bool at X
    rcases X with ⟨x, y⟩
    change x = false at hx
    subst x
    rfl
  obtain ⟨X, hx, he⟩ := hs.approach r Z gate reach start
    (fun _ _ _ _ h => h) step (1 / 2) (by norm_num)
  change Bool × Bool at X
  rcases X with ⟨x, y⟩
  change x = false at hx
  subst x
  change (dist false true).val + (dist y (S (r.val + 1))).val ≤ std (1 / 2 : ℝ) at he
  have bad : (dist false true).val ≤ std (1 / 2 : ℝ) :=
    le_trans (le_add_of_nonneg_right (W.nd_nonneg y (S (r.val + 1)))) he
  change hyVal (std (1 : ℝ)) ≤ hyVal (std (1 / 2 : ℝ)) at bad
  rw [hyVal_std, hyVal_std] at bad
  have absurd_le : (1 : ℝ) ≤ 1 / 2 := (Filter.Germ.coe_le.mp bad).exists.choose_spec
  norm_num at absurd_le
