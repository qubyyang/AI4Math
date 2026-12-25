import Mathlib
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2
import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosureExportRcSqVfMega
import Conjectures.Bsd.ClosureExportHwCoreMega

open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.Ballet
open Conjectures.Bsd.BridgeUpperMega.V2
open Filter

private lemma realMiddle (a b : ℝ) :
    ∃ c : ℝ, ∀ n : ℕ, 2 ≤ a → a ^ ((n+2)*(n+2)) ≤ b →
      a ^ (n+1) ≤ c ∧ c ^ (n+1) ≤ b := by
  by_cases ha : 2 ≤ a
  · have ha1 : 1 < a := lt_of_lt_of_le (by norm_num) ha
    have ex : ∃ m : ℕ, b < a ^ (m*m) := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt b ha1
      exact ⟨j, hj.trans_le (pow_le_pow_right₀ ha1.le (Nat.le_mul_self j))⟩
    let m := Nat.find ex
    refine ⟨a ^ (m-1), ?_⟩
    intro n _ hn
    have hnm : n+2 < m := by
      by_contra! h
      have hm : b < a ^ (m*m) := Nat.find_spec ex
      exact hm.not_ge ((pow_le_pow_right₀ ha1.le (Nat.mul_le_mul h h)).trans hn)
    have hprev : a ^ ((m-1)*(m-1)) ≤ b :=
      le_of_not_gt (Nat.find_min ex (show m-1 < m by omega))
    constructor
    · exact pow_le_pow_right₀ ha1.le (by omega)
    · rw [← pow_mul]
      exact (pow_le_pow_right₀ ha1.le (Nat.mul_le_mul_left _ (by omega))).trans hprev
  · exact ⟨0, fun _ h => (ha h).elim⟩

private lemma hyperMiddle (a b : HReal) (ha : 2 ≤ a) (hb : ∀ n : ℕ, a ^ n < b) :
    ∃ c : HReal, (∀ n : ℕ, a ^ n < c) ∧ (∀ n : ℕ, c ^ n < b) := by
  choose f hf using realMiddle
  let c : HReal := hyLift2 f a b
  have hp (x : HReal) (n : ℕ) :
      hyVal (x ^ n) = Germ.map (fun t : ℝ => t ^ n) (hyVal x) :=
    hyVal_lift1 (fun t : ℝ => t ^ n) x
  have bounds (n : ℕ) : a ^ (n+1) ≤ c ∧ c ^ (n+1) ≤ b := by
    have h1 : hyVal (std (2 : ℝ)) ≤ hyVal a := ha
    have h2 : hyVal (a ^ ((n+2)*(n+2))) ≤ hyVal b := (hb _).le
    change hyVal (a ^ (n+1)) ≤ hyVal c ∧ hyVal (c ^ (n+1)) ≤ hyVal b
    rw [hp] at h2
    rw [hp, hp, show hyVal c = Germ.map₂ f (hyVal a) (hyVal b) from hyVal_lift2 f a b]
    revert h1 h2
    induction hyVal a using Germ.inductionOn with
    | _ x =>
      induction hyVal b using Germ.inductionOn with
      | _ y =>
        intro hx hy
        have hx' : ∀ᶠ w in ShelfModel.full, (2 : ℝ) ≤ x w := hx
        have hy' : ∀ᶠ w in ShelfModel.full, x w ^ ((n+2)*(n+2)) ≤ y w := hy
        exact ⟨(hx'.and hy').mono fun w h => (hf (x w) (y w) n h.1 h.2).1,
          (hx'.and hy').mono fun w h => (hf (x w) (y w) n h.1 h.2).2⟩
  have ha1 : 1 < a := lt_of_lt_of_le (by norm_num) ha
  have hc1 : 1 < c := ha1.trans_le (by simpa only [zero_add, pow_one] using (bounds 0).1)
  exact ⟨c, fun n => (pow_lt_pow_right₀ ha1 (Nat.lt_succ_self n)).trans_le (bounds n).1,
    fun n => (pow_lt_pow_right₀ hc1 (Nat.lt_succ_self n)).trans_le (bounds n).2⟩

private lemma growChain {x y z : HReal} (h : Grow y x 1) (k : Grow z y 1) :
    Grow z x 1 := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  rw [abs_one, mul_one] at hi hj
  refine ⟨i * (j+1), ?_⟩
  rw [abs_one, mul_one]
  have hz : (2 : HReal) ≤ max 2 |z| := le_max_left ..
  have hz1 : (1 : HReal) ≤ max 2 |z| := le_trans (by norm_num) hz
  have hm : max 2 |y| ≤ max 2 |z| ^ (j+1) :=
    max_le (hz.trans (le_self_pow₀ hz1 (Nat.succ_ne_zero j)))
      (hj.trans (pow_le_pow_right₀ hz1 (Nat.le_succ j)))
  exact hi.trans ((pow_le_pow_left₀ (by positivity) hm i).trans_eq (by rw [← pow_mul, mul_comm]))

private lemma largerScale (s : Scale) : ∃ G : Scale, Scale.lt s G := by
  classical
  let a := max 2 |s.cls.out|
  have ha : 2 ≤ a := le_max_left ..
  have hb (n : ℕ) : a ^ n < |horizonH| := by
    apply lt_of_not_ge
    intro hn
    exact s.bound ⟨n, by rw [abs_one, mul_one]; exact hn⟩
  obtain ⟨c, hlarge, hsmall⟩ := hyperMiddle a |horizonH| ha hb
  have hc : 2 ≤ c := ha.trans (by simpa only [pow_one] using (hlarge 1).le)
  have hab : |c| = c := abs_of_nonneg (le_trans (by norm_num) hc)
  have hbelow : BelowHorizon c := by
    rintro ⟨n, hn⟩
    rw [abs_one, mul_one, hab, max_eq_right hc] at hn
    exact (hsmall n).not_ge hn
  let q := Quotient.mk scaleSetoid c
  have heq : Grow c q.out 1 ∧ Grow q.out c 1 := Quotient.exact (Quotient.out_eq q)
  let G : Scale := ⟨q, fun h => hbelow (growChain h heq.1)⟩
  have hrep : Grow G.v c 1 := by
    unfold Scale.v
    split
    next h => exact (show Grow 2 c 1 ∧ Grow c 2 1 from Quotient.exact
        (show Quotient.mk scaleSetoid c = Quotient.mk scaleSetoid 2 from h)).1
    · refine growChain heq.2 ⟨1, ?_⟩
      rw [abs_one, mul_one, pow_one]
      exact (le_max_right (2 : HReal) |q.out|).trans
        ((le_abs_self _).trans (le_max_right _ _))
  refine ⟨G, ?_⟩
  intro hg
  obtain ⟨n, hn⟩ := growChain hrep hg
  rw [hab, abs_one, mul_one] at hn
  have hsv : max 2 |s.v| ≤ a := by
    apply max_le ha
    unfold Scale.v
    split
    · rw [abs_of_pos (by norm_num : (0 : HReal) < 2)]
      exact ha
    · exact (abs_of_nonneg (le_trans (by norm_num : (0 : HReal) ≤ 2) ha)).le
  exact (hlarge n).not_ge (hn.trans (pow_le_pow_left₀ (by positivity) hsv n))

private lemma growDifference {g u v : HReal} (hu : Grow g u 1) (hv : Grow g v 1) :
    Grow g (u-v) 1 := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  rw [abs_one, mul_one] at hi hj
  let a := max 2 |g|
  have ha : 2 ≤ a := le_max_left ..
  have ha1 : 1 ≤ a := le_trans (by norm_num) ha
  have h1 : |u| ≤ a ^ max i j := hi.trans (pow_le_pow_right₀ ha1 (le_max_left ..))
  have h2 : |v| ≤ a ^ max i j := hj.trans (pow_le_pow_right₀ ha1 (le_max_right ..))
  refine ⟨max i j + 1, ?_⟩
  rw [abs_one, mul_one, pow_succ]
  exact (abs_sub u v).trans ((add_le_add h1 h2).trans
    ((mul_two _).ge.trans (mul_le_mul_of_nonneg_left ha (pow_nonneg (zero_le_one.trans ha1) _))))

private lemma resSame (G : Scale) {u v : HReal} (hu : Grow 2 u 1) (hv : Grow 2 v 1) :
    G.res |u-v| = G.res 0 := by
  have htwo : Grow G.v 2 1 := ⟨1, by
    rw [abs_one, mul_one, pow_one, abs_of_pos (by norm_num : (0 : HReal) < 2)]
    exact le_max_left ..⟩
  have hd : Grow G.v |u-v| 1 := by
    unfold Grow
    rw [abs_abs]
    exact growChain (growDifference hu hv) htwo
  have hz : Grow G.v 0 1 := ⟨0, by simp⟩
  have hall (r : G.R) (x : HReal) (hx : Grow G.v x 1) : Grow G.v |r.val-x| 1 := by
    have hr : G.Mod r.val := G.coefficientChoice.property.2.1 r.val (Subtype.property r)
    unfold Grow
    rw [abs_abs]
    exact growDifference hr.1 hx
  unfold Scale.res
  exact congrArg (fun p : G.R → Prop => Classical.epsilon p)
    (funext fun r => propext ⟨fun _ => hall r 0 hz, fun _ => hall r _ hd⟩)

private lemma zeroMuch : Much (2 : HReal) 0 1 := by
  rintro ⟨n, h⟩
  rw [abs_zero, mul_zero, abs_one] at h
  exact one_pos.not_ge h

private lemma stdNonneg {x : ℝ} (h : 0 ≤ x) : (0 : HReal) ≤ std x :=
  Germ.coe_le.mpr (Eventually.of_forall fun _ => h)

private lemma runwayImpossible (G : Scale) (hG : Scale.lt (ScaleSeq.QS 400000) G)
    (runway : BalletRunwayV2) : False := by
  let κ : HX.Sig G := ⟨fixed Unit, 1, one_pos⟩
  let V : HX.SpaceObj G κ := {
    Carrier := fixed Unit
    dim := max 0 (G.res G.v⁻¹)
    dim_nonneg := le_max_left ..
    volumeUnit := 0
    mass := 0
    Sub := Unit
    Flag := Option Bool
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
    nd := fun x y => match x, y with
      | none, some true => G.ofReal 2
      | some false, some false => G.res 0
      | _, _ => 0
    npair := fun _ _ => 0
    ntail := fun _ _ _ => 0
    ntr := fun _ => 0
    nudged := fun _ _ _ => True
    fits := fun _ _ => True
    scaleFlag := fun _ _ => none
    addFlag := fun _ _ => none
    segFlag := fun _ _ _ => none
    moveAut := fun _ x => x
    zeroFlag := none
    unitPt := fun _ => (0, 0) }
  let d : Recipe := ⟨false, 1, 1, Nat.one_pos, one_pos, le_rfl⟩
  let q : Strip := ⟨0, fun _ => 1, 1, fun _ => 1, fun _ => 1, le_rfl,
    fun _ => one_pos, one_pos, fun _ => one_pos⟩
  let p : Play d q 0 V := ⟨none, ⟨none, fun _ => none⟩,
    ⟨some false, fun _ => some false⟩, fun _ => (), fun _ => some true⟩
  have fit : Fit p 1 1 := by
    refine ⟨⟨0, by simp⟩, hG, ?_, ?_, ?_, le_rfl⟩
    · exact le_max_right (0 : G.R) (G.res G.v⁻¹)
    · exact ⟨True.intro, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => zeroMuch, fun _ _ => zeroMuch, (one_pos : (0 : HReal) < 1)⟩
    · refine ⟨⟨0, le_rfl, zero_le_one, ?_⟩, ?_, ?_, ?_⟩
      · intro u v _ _
        change AlmostEq 2 (0 : HReal) (std ((0 : ℝ) * 1) * (G.res |u-v|).val)
        rw [zero_mul, show std (0 : ℝ) = (0 : HReal) from rfl, zero_mul]
        unfold AlmostEq
        rw [sub_zero]
        exact zeroMuch
      · intro s c _ hc
        have ht := stdNonneg (show (0 : ℝ) ≤ 1 * (1 / (1+c)^2) by positivity)
        exact ⟨ht, ht⟩
      · intro u v hu hv
        change AlmostLE 2 (G.res 0).val (std ((1 : ℝ) * 1) * (G.res |u-v|).val)
        rw [resSame G hu hv, one_mul, show std (1 : ℝ) = (1 : HReal) from rfl, one_mul]
        unfold AlmostLE
        rw [sub_self, max_self]
        exact zeroMuch
      · intro j _
        change (0 : HReal)^2 - 0^2 ≤ std ((1 : ℝ) * 1^2)
        rw [sub_self]
        exact stdNonneg (by norm_num)
  let tick : TickOp (V := V) d := fun _ _ _ _ X => X
  let ramp : d.RunIdx → ℝ := fun _ => 0
  let good : (HX.prodObj V V).Flag := (some true, some true)
  have machine : RunMachineV2 p 1 tick ramp := by
    refine ⟨⟨fun _ => none, le_rfl, ?_, ?_⟩⟩
    · intro k _
      change (0 : HReal) ≤ std (20 * room d q 1)
      exact stdNonneg (by norm_num [room, d, q])
    · intro r W _ _ e he
      refine ⟨0, good, fun _ => 0, fun _ => 0, ?_, rfl, ?_, le_rfl, ?_⟩
      · change (0 : HReal) + 0 ≤ 0
        rw [zero_add]
      · exact fun i hi => (Nat.not_lt_zero i hi).elim
      · change (0 : HReal) + 0 ≤ std e
        rw [zero_add]
        exact stdNonneg he.le
  obtain ⟨S, run⟩ := runway p tick ramp fit machine
  let r : d.RunIdx := ⟨0, d.pos⟩
  have gate : p.Gate (r.val+1) good.1 := by
    refine ⟨True.intro, le_rfl, ?_⟩
    intro D
    exact stdNonneg (by norm_num [q])
  let bad : (HX.prodObj V V).Flag := (none, some true)
  have start : Span (HX.prodObj V V) bad (openingV2 p ramp S r) 0 := by
    change (0 : HReal) + 0 ≤ 0
    rw [zero_add]
  obtain ⟨X, hX, hend⟩ := run.approach r good gate gate (fun _ X => X = bad)
    ⟨bad, rfl, start⟩ (fun _ _ _ _ hx => hx) (fun _ _ _ _ _ _ hx => hx) 1 one_pos
  change X = bad at hX
  subst X
  change (2 : HReal) + 0 ≤ 1 at hend
  norm_num at hend

theorem Conjectures.Cuts.Refute3ecca1482e14b493cec48cb1 : ¬ (∀ [Conjectures.Bsd.RcSqVfMega.Pas.BoardAPI], Conjectures.Bsd.PatchUpperFaithfulV2.V2.PasCockpitBoardPackV2Body ∧ Conjectures.Bsd.PatchUpperFaithfulV2.V2.FlatsStampDeployBarrierV2 ∧ Conjectures.Bsd.PatchUpperFaithfulV2.Aligned.HwCoreFoldCoverV2 ∧ Conjectures.Bsd.PatchUpperFaithfulV2.Aligned.BalletRunwayV2 ∧ Conjectures.Bsd.PatchUpperFaithfulV2.Aligned.ExplicitPsiTheoryV2) := by
  intro h
  obtain ⟨G, hG⟩ := largerScale (ScaleSeq.QS 400000)
  exact runwayImpossible G hG (@h ⟨True.intro⟩).2.2.2.1
