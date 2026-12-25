import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV2

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Filter

section
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvCoarseV1

private theorem payloadOfValue (I : NSA.Obj.{0}) (d : G GermKit.D.{0})
    (h : tok d = I.token) : payload (fromPayload I d h) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, h⟩)

private theorem goodZeroOp (D : Script) : Op.Good D.n (0 : D.R) := by
  classical
  let ps := obj_single_tok D.S
  let s := ps.choose
  let α := ps.choose_spec.choose
  have hS : D.S.token = g s α := ps.choose_spec.choose_spec
  have hM : (opObj D.S D.K Gate).token =
      g s (fun k => Matrix (α k) (α k) (MonoidAlgebra D.K Gate)) := by
    rw [opObj, HMatrix, obj₂, Obj.token_ofToken, hS]
    rfl
  let pm := exists_pay ((tok_payload (0 : D.R)).trans hM)
  let r := pm.choose
  let a := pm.choose_spec.choose
  have hp : payload (0 : D.R) =
      G.map (fun β : Type =>
        (⟨Matrix β β (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) D.S.token := by
    exact payloadOfValue (opObj D.S D.K Gate) _ _
  have hz : ∀ᶠ k in base r.stage, a k = 0 := by
    apply pay_eq.mp
    calc
      pay r.stage a = payload (0 : D.R) := pm.choose_spec.choose_spec
      _ = pay s (fun k => (0 : Matrix (α k) (α k) (MonoidAlgebra D.K Gate))) := by
        rw [hp, hS]
        rfl
      _ = _ := (pay_reidx r (fun k =>
        (0 : Matrix (α k) (α k) (MonoidAlgebra D.K Gate)))).symm
  have hh : Op.logHouse (0 : D.R) = 0 := by
    change germ r.stage (fun k => sInf {c : ℝ | 0 ≤ c ∧
      ∀ i j b (v : Arch D.K), ‖v ((a k i j).coeff b)‖ ≤ Real.exp c}) = std (0 : ℝ)
    rw [← germ_const r.stage (0 : ℝ)]
    apply germ_eq.mpr
    filter_upwards [hz] with k hk
    apply IsLeast.csInf_eq
    exact ⟨⟨le_rfl, by simp [hk]⟩, fun _ h => h.1⟩
  refine ⟨⟨∅, Set.finite_empty, ?_⟩, ?_, ?_⟩
  · change ∀ᶠ k in base r.stage, ∀ i j b, (a k i j).coeff b ≠ 0 → b ∈ (∅ : Set Gate)
    filter_upwards [hz] with k hk
    simp [hk]
  · change ∀ᶠ k in base r.stage, ∀ i j b, IsIntegral ℤ ((a k i j).coeff b)
    filter_upwards [hz] with k hk
    simp [hk, isIntegral_zero]
  · refine ⟨0, ?_⟩
    rw [hh, abs_zero, pow_zero, one_mul]
    exact abs_nonneg _

end

private theorem goodScalar [TapeTheory] {D : Script} (S : Square D) :
    ∃ x : NSA.Hy D.K, x ≠ 0 ∧ Op.Good D.n (Op.scalar x : D.R) := by
  classical
  by_contra h
  have hm : S.Module ⊤ := by
    intro f _ _ w w' _
    exact le_top
  have hc : S.PrefixClosed ⊤ := by
    intro w w' _
    exact Stage.Obj.Hom.comap_top _
  have hlen (w : ℝ) : len ((⊤ : S.Sections) w) = max w 0 := S.V_vol w
  have hl := S.tape_valid.len_support hm hc 1 0
  have hg := S.tape_valid.len_gen hm hc (s := 1) (w := 2) (by norm_num)
  rw [hlen, hlen] at hl
  rw [hlen] at hg
  let f : D.R := Op.scalar (0 : NSA.Hy D.K)
  have sub : S.gen ⊤ 1 2 ≤ (S.send f 1 2).map ⊤ := by
    unfold Square.gen
    refine iSup_le fun T => iSup_le fun ht => iSup_le fun hs => iSup_le fun _ => ?_
    obtain ⟨x, rfl⟩ := hs
    have hx : x = 0 := by
      by_contra hn
      exact h ⟨x, hn, ht⟩
    subst x
    exact le_rfl
  have hu := len_mono sub
  rw [Stage.Obj.Hom.len_map, gap, Stage.Obj.len_top, S.V_vol] at hu
  have hn := Stage.Obj.Cut.len_nonneg (S.send f 1 2).ker
  norm_num at hl hg hu
  linarith only [hl, hg, hu, hn]

private theorem branchCover {D : Script} {C : Stage} (V : C.Obj) (P : BAction D V)
    (h0 : Op.Rat D.n (0 : D.R)) (h1 : Op.Rat D.n (1 : D.R))
    [Fintype D.Br] : V.vol ≤ ∑ b : D.Br, len (P.branch b ⊤) := by
  classical
  have rat (A : Set D.Br) : scriptBopRat D (scriptProj D A) := by
    intro b
    unfold scriptProj
    split
    · exact h1
    · exact h0
  have bound (t : Finset D.Br) :
      len ((P.pr (t : Set D.Br)).map ⊤) ≤ ∑ b ∈ t, len (P.branch b ⊤) := by
    induction t using Finset.induction_on with
    | empty =>
      have he : scriptProj D ∅ = 0 := by funext b; simp [scriptProj]
      have hr := rat ∅
      rw [he] at hr
      have ha := P.act_add hr hr
      rw [zero_add] at ha
      have hz : P.act 0 = 0 := add_left_cancel (ha.symm.trans (add_zero _).symm)
      have hb : (P.pr (↑(∅ : Finset D.Br))).map ⊤ = ⊥ := by
        rw [Finset.coe_empty, BAction.pr, he, hz]
        apply le_bot_iff.mp
        exact Stage.Obj.Hom.map_le.mpr fun _ _ => Stage.Obj.Cut.mem_bot.mpr rfl
      rw [hb, Stage.Obj.Cut.len_bot, Finset.sum_empty]
    | @insert b t hbt ih =>
      have he : scriptProj D (↑(insert b t : Finset D.Br)) =
          scriptProj D {b} + scriptProj D (↑t) := by
        funext i
        by_cases hi : i = b
        · subst i
          simp [scriptProj, hbt]
        · simp [scriptProj, hi]
      have ha : P.pr (↑(insert b t : Finset D.Br)) = P.pr {b} + P.pr (↑t) := by
        unfold BAction.pr
        rw [he, P.act_add (rat _) (rat _)]
      let X := P.branch b ⊤
      let Y := (P.pr (↑t)).map ⊤
      have hs : (P.pr (↑(insert b t : Finset D.Br))).map ⊤ ≤ X ⊔ Y := by
        rw [ha]
        apply Stage.Obj.Hom.map_le.mpr
        intro x hx
        exact Stage.Obj.Cut.mem_sup.mpr
          ⟨_, (P.pr {b}).map_mem hx, _, (P.pr (↑t)).map_mem hx, rfl⟩
      rw [Finset.sum_insert hbt]
      refine (len_mono hs).trans (le_trans ?_ (add_le_add le_rfl ih))
      change len (X ⊔ Y) ≤ len X + len Y
      rw [← len_val]
      exact le_add_of_nonneg_left (Stage.Obj.Cut.len_nonneg _)
  have hu : P.pr (↑(Finset.univ : Finset D.Br)) = V.id := by
    have he : scriptProj D (↑(Finset.univ : Finset D.Br)) = 1 := by
      funext b
      simp [scriptProj]
    rw [BAction.pr, he, P.act_one]
  have hb := bound Finset.univ
  rw [hu, Stage.Obj.Hom.id_map] at hb
  exact hb

private theorem noFolded [TapeTheory] {D : Script} (S : FoldedSq D) : False := by
  classical
  letI : Fintype D.Br := Fintype.ofFinite _
  obtain ⟨x, hx, hgood⟩ := goodScalar S.toSquare
  have h0 : Op.Rat D.n (0 : D.R) :=
    ⟨x, hx, hgood, by rw [mul_zero]; exact goodZeroOp D⟩
  have h1 : Op.Rat D.n (1 : D.R) := ⟨x, hx, hgood, by rw [mul_one]; exact hgood⟩
  let s := S.long 0
  have hw : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  obtain ⟨w, hw'⟩ := S.surj s
  have ha : History.Active ([] : S.tape.Hist) := by simp [History.Active, History.At]
  have hb : History.On S.Good ([] : S.tape.Hist) := by simp [History.On]
  have hv := S.tie.ev_le ha hb s w
  rw [S.tape_valid.sol_nil, Pi.top_apply, Stage.Obj.Hom.map_top,
    Stage.Obj.Hom.range_eq_top.mpr hw'] at hv
  have hview := top_unique hv
  have hlen (b : D.Br) :
      len ((S.slot s).branch b ⊤) ≤ s.val.width / scriptG D := by
    have he := S.tie.len_branch s b (S.tie.good_hn ha hb w)
    rw [hview] at he
    rw [he]
    have ht := len_le_total (S.tape.hn [] w)
    rw [S.tape_valid.total_cut] at ht
    have hg : 0 < scriptG D := by
      unfold scriptG
      exact add_pos_of_pos_of_nonneg (Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _)))
        (Nat.cast_nonneg _)
    exact mul_le_of_le_one_right (div_pos hw hg).le ht
  have hcov := branchCover (S.slot s).obj (S.slot s).toBAction h0 h1
  rw [S.slot_vol] at hcov
  have h := hcov.trans (Finset.sum_le_sum fun b _ => hlen b)
  have hcard : Fintype.card D.Br = Module.finrank ℚ D.K :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank ℚ D.K)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_div_assoc] at h
  have hp : 0 < Real.log (1 + Real.exp 1) :=
    Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))
  have hg : 0 < scriptG D := add_pos_of_pos_of_nonneg hp (Nat.cast_nonneg _)
  have bad := (le_div_iff₀ hg).mp h
  unfold scriptG at bad
  linarith only [bad, mul_pos hw hp]

private theorem evalDegreeBound {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    (A B : W.Bundle) (f : Stage.Obj.Hom A.obj B.obj) (ha : A.Semistable)
    (hf : A.Fee B f 0) (hr : f.map ⊤ = ⊤) (Y : B.obj.Cut) :
    B.deg Y ≤ B.deg ⊤ := by
  have h := WC.Sound.rebate hf ⊤ Y ∅ (fun _ => 0) (by simp)
  have he : A.deg ⊤ = 0 := ha.top
  simp only [he, zero_add, Finset.sum_empty, WithBot.coe_zero, add_zero, hr,
    top_sup_eq] at h
  exact h.trans ((add_le_add (ha.le _) le_rfl).trans_eq (zero_add _))

private theorem modifyDegreeBound {V : Type} {wt : V → ℝ} {W : WC wt}
    (A : W.Bundle) (L : A.face.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (hl : ∀ v, L v ≤ A.base v) (X : A.obj.Cut) :
    (A.modify L h).deg X ≤ A.deg X := by
  have finite (B : W.Bundle) (U : B.obj.Cut) :
      Function.HasFiniteSupport (fun v => wt v * (B.red v U).idx (B.base v) (B.coat.origin v)) := by
    apply eventually_cofinite.mp
    filter_upwards [B.coat.near] with v hv
    rw [hv, Tower.Sub.idx_self, mul_zero]
  unfold WC.Bundle.deg
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  refine finsum_le_finsum (finite (A.modify L h) X) (finite A X) fun v => ?_
  exact mul_le_mul_of_nonneg_left ((A.red v X).idx_mono_left (hl v) _) (W.pos v).le

private theorem slotFeeBound {D : Script} (S : Square D) (s : S.menu) :
    0 ≤ S.ordinary s ∧ ∀ p, 0 ≤ S.extra s p := by
  let w := s.val.width
  let A := S.V w
  let B := (S.slot s).can w
  let f := S.ev s w
  have hw : 0 < w := mul_pos s.val.t_pos s.val.toBand.ell_pos
  have hr : f.map ⊤ = ⊤ := by
    apply eq_of_len_eq le_top
    rw [Stage.Obj.Hom.len_map_of_injective (S.inj s (le_refl w)), Stage.Obj.len_top,
      Stage.Obj.len_top]
    rw [S.V_vol, S.slot_vol, max_eq_left hw.le]
  have bound := evalDegreeBound A B f (S.neutral w) (S.ev_integral s w) hr
  have top : B.deg ⊤ = ↑(B.mass) := (WC.Sound.good_top B).price
  have hpos : 0 ≤ B.mass := by
    have h := bound ⊥
    rw [WC.Sound.deg_bot, top] at h
    exact WithBot.coe_le_coe.mp h
  refine ⟨hpos, fun p => sub_nonneg.mpr ?_⟩
  let X := S.probe s p
  let B' := S.shrunk s p w
  have h : B'.deg X ≤ B.deg X :=
    modifyDegreeBound B (S.shrink s p) (S.shrink_fin s p) (S.shrink_le s p) X
  have hu := (h.trans (bound X)).trans_eq top
  change B'.price X ≤ B.mass
  unfold WC.Bundle.price
  cases he : B'.deg X with
  | bot => exact hpos
  | coe r =>
    rw [he] at hu
    exact WithBot.coe_le_coe.mp hu

private theorem squareFeeBound {D : Script} (S : Square D) (b : Fee D) : 0 ≤ S.fee b := by
  classical
  unfold Cabinet.fee
  split
  · rename_i h
    let s : S.menu := ⟨b.slot, h.mem⟩
    have hb := slotFeeBound S s
    cases b.probe with
    | none => exact hb.1
    | some p => exact hb.2 p
  · exact le_rfl

theorem Conjectures.Bsd.ShaAvImpossibleV2OpsTheory : (Conjectures.Bsd.ShaAvImpossibleV2.BlockOpsTheoryV2) := by
  intro _ _
  have prices : PriceTheory := by
    refine { price := ?_, inc := ?_, fee_nonneg := fun S b => squareFeeBound S b }
    · intro D S
      exact (noFolded S).elim
    · intro D S
      exact (noFolded S.toFoldedSq).elim
  refine { toPriceTheory := prices, space := ?_ }
  intro D p hp M hc
  constructor
  · refine ⟨∅, Set.countable_empty, ?_⟩
    intro m
    exact (noFolded (m 0).val.toFoldedSq).elim
  · intro m
    exact (noFolded m.val.toFoldedSq).elim
  · intro m
    exact (noFolded m.val.toFoldedSq).elim
