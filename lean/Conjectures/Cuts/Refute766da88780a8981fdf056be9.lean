import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialL2V1

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Filter

namespace Conjectures.Bsd.ShaAvInitialL2V1.GeoExample

private theorem inhabited_of_power (I : Obj.{0}) (s : HN)
    (h : hcard I = Scale.htwoPow s) : Nonempty I := by
  classical
  obtain ⟨j, A, n, hA, hn⟩ := pair_surj I.token (germEquiv ℕ s)
  have he := congrArg (germEquiv ℕ) h
  simp only [hcard, Scale.htwoPow, hyMap, Equiv.apply_symm_apply, ← hA, ← hn,
    G.map_g] at he
  have hne : ∀ᶠ i in base j, Nonempty (A i) := by
    refine (geq.mp he).mono fun i hi => ?_
    have hc : Nat.card (A i) ≠ 0 := by
      change Nat.card (A i) = 2 ^ n i at hi
      rw [hi]
      exact pow_ne_zero _ (by decide)
    exact (Nat.card_ne_zero.mp hc).1
  obtain ⟨r, _, hr⟩ := reindex_of_eventually hne
  let x : ∀ i, A (r i) := fun i => Classical.choice (hr i)
  exact ⟨fromPayload I (pay r.stage x)
    ((tok_pay _ x).trans ((g_reidx r A).trans hA))⟩

private theorem sampling : SAM.NeedsSampling := by
  intro G kx C c V _ _ _ I D _ _ _ hD _ _ P hP _ eps he _ a _
  obtain ⟨s, hs⟩ := hD
  obtain ⟨d⟩ := inhabited_of_power D s hs
  have hp : 0 < P := lt_of_lt_of_le (by norm_num) hP
  refine ⟨⟨c.q ^ a, rfl, fun _ _ => 0⟩, hp, he, fun _ => ⟨d, ?_⟩⟩
  change |(0 : HR)| ≤ P + eps.val
  rw [abs_zero]
  exact (add_pos hp he).le

private theorem pow_bounds (t : HN) :
    let x := hnatToReal (Scale.htwoPow t)
    0 < x ∧ |hlog x| ≤ x := by
  obtain ⟨j, f, rfl⟩ := hy_single_germ t
  simp only [hnatToReal, Scale.htwoPow, hlog, hyMap_germ]
  let x : Sample → ℝ := fun i => ((2 ^ f i : ℕ) : ℝ)
  have h1 (i : Sample) : 1 ≤ x i := by
    change 1 ≤ ((2 ^ f i : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ f i from Nat.pow_pos (by decide))
  have h0 : (0 : HR) = germ j (fun _ => (0 : ℝ)) := (germ_const j 0).symm
  have hn : 0 ≤ germ j (fun i => Real.log (x i)) := by
    rw [h0]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => Real.log_nonneg (h1 i))
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun i => zero_lt_one.trans_le (h1 i))
  · change |germ j (fun i => Real.log (x i))| ≤ germ j x
    rw [abs_of_nonneg hn]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i =>
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (h1 i))).trans
        (sub_le_self _ zero_le_one))

private theorem large : Geo.Large (Ej 4) := by
  obtain ⟨hp, hl⟩ := pow_bounds (Ejbits 4)
  change 0 < Ej 4 at hp
  change |hlog (Ej 4)| ≤ Ej 4 at hl
  refine ⟨hp, ⟨0, ?_⟩, ?_⟩
  · simpa only [pow_zero, one_mul, abs_one, abs_of_pos hp] using
      (show (1 : HR) ≤ Ej 4 from by
        obtain ⟨j, f, hf⟩ := hy_single_germ (Ejbits 4)
        rw [Ej, EjN, ← hf, Scale.htwoPow, hnatToReal, hyMap_germ, hyMap_germ]
        change std (1 : ℝ) ≤ _
        rw [← germ_const j (1 : ℝ)]
        exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => by
          exact_mod_cast (show 1 ≤ (2 : ℕ) ^ f i from Nat.pow_pos (by decide))))
  · rintro ⟨m, hm⟩
    apply ej_below 4
    refine ⟨m, ?_⟩
    simp only [abs_one, mul_one] at hm ⊢
    exact hm.trans (pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _))
      (max_le_max_left 2 (hl.trans (le_abs_self _))) m)

private def roomSize (k : ℕ) : ℕ := 2 ^ ((2 ^ k : ℕ) ^ 10)

private def slow (n : ℕ) :=
  Nat.findGreatest (fun k => roomSize k ≤ max 2 (horizonCount n)) n

private theorem outer_large (n : ℕ) :
    ∀ᶠ i in base Stage.first, n ≤ i.head.outer := by
  change ∀ᶠ w in full, n ≤ w.head.outer
  exact plane (Plane.outer_ge n)

private theorem slow_ge {k n : ℕ} (hk : k ≤ n) (hr : roomSize k < horizonCount n) :
    k ≤ slow n :=
  Nat.le_findGreatest (P := fun a => roomSize a ≤ max 2 (horizonCount n))
    hk (hr.le.trans (le_max_right _ _))

private theorem slow_large (k : ℕ) :
    ∀ᶠ i in base Stage.first, k ≤ slow i.head.outer := by
  obtain ⟨m, hm⟩ := horizonCount_gt_nat (roomSize k)
  filter_upwards [outer_large k, outer_large m] with i hk hi
  exact slow_ge hk (hm i.head.outer hi)

private def ticks : HN := germ Stage.first (fun i => slow i.head.outer)

private theorem real_two_pow (m : ℕ) :
    (2 : HR) ^ m = std ((2 ^ m : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact hyMap_std (fun x : ℝ => x ^ m) 2

private theorem unbounded : Much 1 1 (hnatToReal ticks) := by
  rintro ⟨m, hm⟩
  have ht : (2 : HR) ^ m < hnatToReal ticks := by
    rw [real_two_pow, ← germ_const Stage.first, ticks, hnatToReal, hyMap_germ]
    refine (hyPred₂_iff (· < ·)).mpr ?_
    filter_upwards [slow_large (2 ^ m + 1)] with i hi
    exact_mod_cast (show 2 ^ m < slow i.head.outer from hi)
  simp only [abs_one, mul_one, max_eq_left (by norm_num : (1 : HR) ≤ 2)] at hm
  exact ht.not_ge ((le_abs_self _).trans hm)

private theorem bit_bound (n : ℕ) :
    slow n * slow n ^ 3 ≤ ((max 2 n) ^ (510000000 + 1)) ^ (2 + 1) := by
  have hs : slow n ≤ max 2 n :=
    (Nat.findGreatest_le (P := fun k => roomSize k ≤ max 2 (horizonCount n)) n).trans
      (le_max_right _ _)
  rw [← pow_mul, mul_comm (slow n), ← pow_succ]
  exact (Nat.pow_le_pow_left hs 4).trans
    (Nat.pow_le_pow_right (by exact lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _))
      (by decide))

private theorem germ_pow_nat (f : Sample → ℕ) (n : ℕ) :
    germ Stage.first f ^ n = germ Stage.first (fun i => f i ^ n) :=
  hyMap_germ (fun x : ℕ => x ^ n) Stage.first f

private theorem clock_bound :
    (EjS 2).Mod (hnatToReal (Scale.htwoPow (ticks * ticks ^ 3))) := by
  have he : ticks * ticks ^ 3 =
      germ Stage.first (fun i => slow i.head.outer * slow i.head.outer ^ 3) := by
    rw [ticks, germ_pow_nat]
    exact hyMap₂_germ (· * ·) Stage.first _ _
  have hl : hnatToReal (Scale.htwoPow (ticks * ticks ^ 3)) ≤ Ej 2 := by
    simp only [he, Ej, EjN, Ejbits, Qbits, idx, germ_pow_nat, Scale.htwoPow, hnatToReal,
      hyMap_germ]
    refine (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => ?_)
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (bit_bound i.head.outer)
  have hr : scaleSetoid.r (EjS 2).cls.out (Ej 2) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk scaleSetoid (Ej 2)))
  obtain ⟨m, hm⟩ := hr.2
  have hx := (pow_bounds (ticks * ticks ^ 3)).1
  refine ⟨m, ?_⟩
  rw [abs_of_pos hx]
  refine hl.trans ((le_abs_self _).trans (hm.trans ?_))
  simp only [abs_one, mul_one]
  exact pow_le_pow_left₀ (le_trans (by norm_num) (le_max_left _ _))
    (le_trans (le_abs_self (EjS 2).v) (le_max_right _ _)) m

private def clock : SAM.Clock (EjS 2) where
  L := ticks
  g := ticks
  g_inf := unbounded
  g_le := le_rfl
  N_mod := clock_bound
  room := by
    simp only [ticks, Scale.htwoPow, hyMap_germ, germ_pow_nat, horizonN]
    refine (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun i => ?_)
    exact Nat.findGreatest_spec
      (P := fun k => roomSize k ≤ max 2 (horizonCount i.head.outer))
      (Nat.zero_le i.head.outer) (show roomSize 0 ≤ max 2 (horizonCount i.head.outer)
        from le_max_left 2 _)

private theorem clock_long (n : ℕ) : std n ≤ clock.q := by
  rw [← germ_const Stage.first, SAM.Clock.q]
  change _ ≤ Scale.htwoPow ticks
  rw [ticks, Scale.htwoPow, hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr ((slow_large n).mono fun _ h =>
    h.trans Nat.lt_two_pow_self.le)

private theorem almost {x y : HR} (g : HR) (h : x ≤ y) : AlmostLE g x y := by
  rintro ⟨m, hm⟩
  rw [max_eq_right (sub_nonpos.mpr h), abs_zero, mul_zero, abs_one] at hm
  exact one_pos.not_ge hm

private abbrev B := ULift.{1} Bool
private def lo : B := ⟨false⟩
private def hi : B := ⟨true⟩
private def members (u : B) : Set B := {x | x = lo ∨ u.down = true}
private def meet (u v : B) : B := ⟨u.down && v.down⟩
private def join (u v : B) : B := ⟨u.down || v.down⟩
private def size (u : B) : HR := if u.down then 1 else 0

private theorem mem_meet (u v x : B) :
    x ∈ members (meet u v) ↔ x ∈ members u ∧ x ∈ members v := by
  simp only [members, Set.mem_ofPred_eq, meet, Bool.and_eq_true]
  tauto

private theorem mem_join (u v x : B) :
    x ∈ members (join u v) ↔ x ∈ members u ∨ x ∈ members v := by
  simp only [members, Set.mem_ofPred_eq, join, Bool.or_eq_true]
  tauto

private theorem down_mono {u v : B} (h : members u ⊆ members v)
    (hu : u.down = true) : v.down = true := by
  have hv : hi ∈ members v := h (show hi ∈ members u from Or.inr hu)
  exact Or.resolve_left hv (by simp [hi, lo])

private theorem size_mono {u v : B} (h : members u ⊆ members v) : size u ≤ size v := by
  by_cases hu : u.down = true
  · simp [size, hu, down_mono h hu]
  · simp only [size, ite_eq_right hu]
    split <;> simp

private def sig (G : Scale) : HX.Sig G where
  knobs := {
    Wire := B
    Arr := fun _ _ => Unit
    ar := fun _ => True
    prodCore := fun _ _ => lo
    idCore := fun _ => ()
    compCore := fun _ _ => ()
    pairCore := fun _ _ => ()
    fstCore := fun _ _ => ()
    sndCore := fun _ _ => ()
    inlCore := fun _ _ => ()
    inrCore := fun _ _ => ()
    piCore := fun _ => lo
    evalCore := fun _ _ => ()
    zeroArr := fun _ _ => ()
    addArr := fun _ _ => ()
    negArr := fun _ => ()
  }
  small_ar := fun _ _ => trivial

private def model (G : Scale) : HX G (sig G) where
  Pin := fun _ _ => B
  zeroPin := fun _ _ => lo
  addPin := fun x _ => x
  negPin := fun x => x
  Zone := fun _ => B
  repr := fun _ u => members u
  length := fun u => Scale.R.of (size u)
  act := fun _ x => x
  act_add := fun _ _ _ => rfl
  act_id := fun _ => rfl
  act_comp := fun _ _ _ => rfl
  act_add_map := fun _ _ _ => rfl
  repr_add_mem := by
    intro A U s x y hx hy
    exact hx
  botZone := fun _ => lo
  topZone := fun _ => hi
  infZone := fun u v => meet u v
  supZone := fun u v => join u v
  imageZone := fun u _ => u
  cutZone := fun _ _ => lo
  prodZone := fun u v => meet u v
  piZone := by
    intro I hI A zones
    exact lo
  repr_inf_left := fun u v x h => ((mem_meet u v x).mp h).1
  repr_inf_right := fun u v x h => ((mem_meet u v x).mp h).2
  subset_repr_inf := fun _ u v h k x hx => (mem_meet u v x).mpr ⟨h hx, k hx⟩
  repr_sup_left := fun u v x h => (mem_join u v x).mpr (Or.inl h)
  repr_sup_right := fun u v x h => (mem_join u v x).mpr (Or.inr h)
  repr_sup_le := fun u v _ h k x hx => ((mem_join u v x).mp hx).elim (fun t => h t) (fun t => k t)
  repr_bot := by
    intro A s
    change members lo = {lo}
    ext x
    simp [members, lo]
  repr_image := by
    intro A B' u f s y
    exact ⟨fun h => ⟨y, h, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
  repr_cut := by
    intro A B' u f s x
    change x ∈ members lo ↔ x ∈ members u ∧ x = lo
    constructor
    · intro h
      have e : x = lo := Or.resolve_right h (by simp [lo])
      exact ⟨Or.inl e, e⟩
    · exact fun h => Or.inl h.2
  repr_prod := by
    intro A B' u v s z
    exact mem_meet u v z
  length_bot := fun _ => rfl
  length_mono := fun _ _ h => almost G.v (size_mono h)
  rank_length := by
    intro A B' u f
    change Scale.R.of (G := G) (0 + size u) = Scale.R.of (size u)
    rw [zero_add]
  ext := by
    intro A u v h
    change members u = members v at h
    change (u : B) = v
    have hd : u.down = true ↔ v.down = true :=
      ⟨down_mono h.subset, down_mono h.symm.subset⟩
    cases u with
    | up a =>
      cases v with
      | up b => cases a <;> cases b <;> simp_all

private def line (G : Scale) : (model G).Obj where
  wire := lo
  num := lo
  den := hi
  le := fun _ _ => Or.inr rfl

private theorem line_dim (G : Scale) : (line G).dim = 1 := by
  change Scale.R.of (G := G) ((1 : HR) - 0) = Scale.R.of 1
  rw [sub_zero]

private theorem binary {G : Scale} (U : (line G).Sub) :
    U.dim.val = 0 ∨ U.dim.val = 1 := by
  change size U.zone - 0 = 0 ∨ size U.zone - 0 = 1
  simp only [sub_zero, size]
  split <;> simp

private theorem all_std {A : Type} [Finite A] (x : fixed A) : ∃ a : A, std a = x := by
  obtain ⟨j, f, hf⟩ := hy_single_germ (α := A) x
  obtain ⟨a, ha⟩ := (Ultrafilter.eventually_exists_iff
    (f := uf.map (trim j)) (P := fun a i => a = f i)).mp
      (Eventually.of_forall fun i => ⟨f i, rfl⟩)
  exact ⟨a, (germ_const j a).symm.trans ((germ_eq.mpr ha).trans hf)⟩

private theorem payload_back {I : Obj.{0}} (d : G D.{0}) (h : tok d = I.token) :
    payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, h⟩)

private def liftPerm {A : Type} (p : Equiv.Perm A) : HPerm (fixed A) :=
  fromPayload _ (gc D.{0} (D.mk (A ≃ A) p)) (by
    rw [HPerm, HEquiv, obj₂, Obj.token_ofToken]
    rfl)

private theorem dyn_apply {A T : Type} {p : A ≃ A} {q : T ≃ T} {x : A} {y : T}
    (hp : D.mk (T ≃ T) q = D.mk (A ≃ A) p) (hx : D.mk T y = D.mk A x) :
    D.mk T (q y) = D.mk A (p x) := by
  have ht := (D.mk.inj hx).1
  subst T
  rw [dyn_inj hp, dyn_inj hx]

private theorem at_const {j : Stage} {f : Sample → D.{0}} {d : D.{0}}
    (h : g j f = gc D.{0} d) : ∀ᶠ i in base j, f i = d :=
  (geq (j := j) (x := f) (y := fun _ => d)).mp h

private theorem apply_lift {A : Type} (p : Equiv.Perm A) (x : A) :
    SAM.hpermApply (liftPerm p) (std x) = std (p x) := by
  classical
  let I := fixed A
  let s := tokStage I
  let T := tokRep I
  have hI : I.token = g s T := tok_eq I
  have hP : (HPerm I).token = g s (fun i => T i ≃ T i) := by
    rw [HPerm, HEquiv, obj₂, Obj.token_ofToken, hI]
    rfl
  let pg := exists_pay ((tok_payload (liftPerm p)).trans hP)
  let r := pg.choose
  let q := pg.choose_spec.choose
  let px := exists_pay ((tok_payload (I := I) (std x)).trans (hI.trans (g_reidx r T).symm))
  let t := px.choose
  let y := px.choose_spec.choose
  let d := pay t.stage (fun i => q (t i) (y i))
  have hd : tok d = I.token := (tok_pay t.stage _).trans (by
    change g t.stage (fun i => T (r (t i))) = I.token
    rw [g_reidx t (fun i => T (r i)), g_reidx r T, hI])
  have hq : pay t.stage (fun i => q (t i)) = gc D.{0} (D.mk (A ≃ A) p) := by
    refine (pay_reidx t q).trans (pg.choose_spec.choose_spec.trans ?_)
    unfold liftPerm
    rw [payload_back]
  have hy : pay t.stage y = gc D.{0} (D.mk A x) := px.choose_spec.choose_spec
  apply payload_inj (I := I)
  change payload (fromPayload I d hd) = gc D.{0} (D.mk A (p x))
  rw [payload_back]
  change g t.stage (fun i => D.mk (T (r (t i))) (q (t i) (y i))) =
    g t.stage (fun _ => D.mk A (p x))
  exact geq.mpr (((at_const hq).and (at_const hy)).mono fun _ h => dyn_apply h.1 h.2)

private theorem fixed_card (A : Type) : hcard (fixed A) = std (Nat.card A) :=
  (germEquiv ℕ).symm_apply_apply (std (Nat.card A))

private theorem testable (A : Type) [Finite A] : Testable (fixed A) := by
  constructor
  · constructor
    change (gc Prop (Finite A)).1 = (gc Prop True).1
    rw [show Finite A = True from propext (iff_true_intro inferInstance)]
  · rw [fixed_card, hnatToReal, hyMap_std]
    let n := Nat.card A
    refine ⟨n, ?_⟩
    have hn : 0 ≤ std (n : ℝ) := std_strictMono.monotone (Nat.cast_nonneg n)
    rw [abs_one, mul_one, abs_of_nonneg hn]
    calc
      std (n : ℝ) ≤ (2 : HR) ^ n := by
        rw [real_two_pow]
        exact std_strictMono.monotone (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (le_max_left _ _) n

private def step (m : ℕ) : Equiv.Perm (ZMod m) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv := fun x => add_sub_cancel_right x 1
  right_inv := fun x => sub_add_cancel x 1

private theorem constant_cycle (m : ℕ) [NeZero m] (u : fixed (ZMod m) → HR)
    (h : ∀ i, u i = u (SAM.hpermApply (liftPerm (step m)) i)) :
    ∀ i j, u i = u j := by
  have hc (k : ℕ) : u (std (k : ZMod m)) = u (std (0 : ZMod m)) := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      have hk := h (std (k : ZMod m))
      rw [apply_lift] at hk
      rw [Nat.cast_succ]
      exact hk.symm.trans ih
  have hall (i : fixed (ZMod m)) : u i = u (std (0 : ZMod m)) := by
    obtain ⟨a, rfl⟩ := all_std i
    simpa only [ZMod.natCast_zmod_val] using hc a.val
  exact fun i j => (hall i).trans (hall j).symm

private theorem binary_gap {x y : HR} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hne : x ≠ y) : |x - y| ^ 2 = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at *

private theorem expands (G : Scale) (d : G.R) (m : ℕ) [NeZero m] :
    SAM.Expands d (line G) (J := fixed Unit) (I := fixed (ZMod m))
      (fun _ => liftPerm (step m)) := by
  intro F hf e he
  let u := fun i => ((F i).cut 0).dim.val
  have dist (i j : fixed (ZMod m)) : ((F i).dist (F j)).val ^ 2 = |u i - u j| ^ 2 := by
    simp only [HX.Obj.Flag.dist, Scale.R.of, (hf i).2 1 le_rfl, (hf j).2 1 le_rfl,
      sub_self, abs_zero, add_zero, u]
  have edge (i : fixed (ZMod m)) : |u i - u (SAM.hpermApply (liftPerm (step m)) i)| ^ 2 ≤ e :=
    (dist _ _).symm.trans_le (he (std ()) i)
  have hn : 0 ≤ e := (sq_nonneg _).trans (edge (std (0 : ZMod m)))
  refine ⟨e, ?_, almost d.val (le_mul_of_one_le_left hn (by norm_num))⟩
  intro i j
  rw [dist]
  by_cases hij : u i = u j
  · simpa only [hij, sub_self, abs_zero, zero_pow (by decide : 2 ≠ 0)] using hn
  · rw [binary_gap (binary _) (binary _) hij]
    by_contra! hlt
    apply hij
    refine constant_cycle m u ?_ i j
    intro k
    by_contra hk
    have hk' := edge k
    rw [binary_gap (binary _) (binary _) hk] at hk'
    exact hlt.not_ge hk'

private theorem port_aux (n : ℕ) (hn : (2 : HN) ^ 50 = std n) :
    SAM.Port clock (line (EjS 2)) := by
  let m := 2 ^ n
  have : NeZero m := ⟨pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)⟩
  refine ⟨fixed (ZMod m), fixed Unit, testable _, testable _, ⟨std (0 : ZMod m)⟩,
    ⟨std ()⟩, std n, 0, hn.le, clock_long n, ?_, ?_, ?_, fun _ => liftPerm (step m),
    expands _ _ m⟩
  · rw [mul_zero]
    change std (0 : ℕ) ≤ std n
    rw [← germ_const Stage.first 0, ← germ_const Stage.first n]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.zero_le n)
  · rw [fixed_card, Nat.card_eq_fintype_card, ZMod.card, Scale.htwoPow, hyMap_std]
  · change hcard (fixed Unit) = Scale.htwoPow (std 0)
    rw [fixed_card, Scale.htwoPow, hyMap_std, Nat.card_eq_fintype_card]
    simp

private theorem port : SAM.Port clock (line (EjS 2)) :=
  port_aux (2 ^ 50) (hyMap_std (fun x : ℕ => x ^ 50) 2)

private theorem no_goal : ¬ Geo.Goal := by
  intro h
  obtain ⟨S, _, veto⟩ := h (Ej 4) large
  let V := line (EjS 2)
  let a : Housing.Action (Geo.env (Ej 4)) S V :=
    ⟨fun _ => HX.Obj.Hom.id V, fun _ => HX.Obj.Hom.id V⟩
  have active : Geo.Active (Ej 4) a := by
    intro g _
    rfl
  have hs : Scale.leScale (EjS 2) (EjS 2) := ⟨1, by simp⟩
  exact veto hs V (line_dim _) a active clock port

end Conjectures.Bsd.ShaAvInitialL2V1.GeoExample

open Conjectures.Bsd.ShaAvInitialL2V1.GeoExample

theorem Conjectures.Cuts.Refute766da88780a8981fdf056be9 : ¬ (Conjectures.Bsd.ShaAvInitialL2V1.BlockGeoGoal) := by
  exact fun h => no_goal (h sampling)
