import Conjectures.Bsd.ClosureExportShaPackF

open Filter Set Topology
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.ShaPackF

namespace Conjectures.Bsd.ShaPackF.HNProof

section
variable {L : Type 1} [RankLat L] {D : Delay L}

private theorem gapBound (h : D.Good) {X Y : L} (hX : D.Small X) (hY : D.Small Y)
    (s t : ℝ) :
    (t - s) * gap X Y ≤ D.value s - (D.deg X + s * len X) +
      (D.value t - (D.deg Y + t * len Y)) := by
  have hv : t * (len (X ⊓ Y) + len (X ⊔ Y)) = t * (len X + len Y) := by
    rw [len_val]
  rw [gap_eq]
  linarith only [hv, h.super hX hY, h.bound (h.inf hX hY) s, h.bound (h.sup hX hY) t]

private theorem optMono (h : D.Good) {X Y : L} {s t : ℝ}
    (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y := by
  have k := gapBound h hX.1 hY.1 s t
  rw [hX.2, hY.2, sub_self, sub_self, add_zero] at k
  apply gap_eq_zero.mp
  exact le_antisymm (le_of_not_gt fun hg => k.not_gt (mul_pos (sub_pos.mpr hlt) hg))
    (gap_nonneg X Y)

private theorem rightLimit (h : D.Good) {s : ℝ} {f : ℝ → L}
    (hf : ∀ t, s < t → D.Opt t (f t)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s)) := by
  let Z := ⨅ t : Ioi s, f t
  have hm : Monotone (fun t : Ioi s => f t) := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    · exact optMono h (hf a a.property) (hf b b.property) hab
  have lim : Tendsto f (𝓝[>] s) (𝓝 Z) := by
    rw [← map_coe_Ioi_atBot, tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  obtain ⟨Y, hY⟩ := h.attain s
  have idlim : Tendsto (fun t : ℝ => t) (𝓝[>] s) (𝓝 s) := nhdsWithin_le_nhds
  have aux := ((idlim.mul_const (len Y)).const_add (D.deg Y)).sub
    (idlim.mul (tendsto_len lim))
  have hz : D.Small Z ∧ D.deg Y + s * len Y - s * len Z ≤ D.deg Z := by
    apply h.closed.mem_of_tendsto (lim.prodMk_nhds aux)
    apply eventually_nhdsWithin_of_forall
    intro t ht
    have ho := hf t ht
    exact ⟨ho.1, sub_le_iff_le_add.mpr ((h.bound hY.1 t).trans_eq ho.2.symm)⟩
  have opt : D.Opt s Z := by
    refine ⟨hz.1, le_antisymm (h.bound hz.1 s) ?_⟩
    rw [← hY.2]
    exact sub_le_iff_le_add.mp hz.2
  have eq : D.leader s = Z := by
    refine le_antisymm (sSup_le ?_) (le_sSup (s := {U | D.Opt s U}) opt)
    intro U hU
    exact le_iInf fun t => optMono h hU (hf t t.property) t.property
  rw [eq]
  exact ⟨opt, lim⟩

private theorem optLeader (h : D.Good) (s : ℝ) : D.Opt s (D.leader s) := by
  choose f hf using h.attain
  exact (rightLimit h (s := s) (f := f) (fun t _ => hf t)).1

private theorem leaderMono (h : D.Good) : Monotone D.leader := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  · exact optMono h (optLeader h s) (optLeader h t) hst

private theorem leaderRight (h : D.Good) (s : ℝ) :
    Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (rightLimit h (s := s) (f := D.leader) (fun t _ => optLeader h t)).2

private theorem leaderCountable (h : D.Good) :
    Set.Countable {s : ℝ | ¬ ContinuousAt D.leader s} := by
  have m := leaderMono h
  apply (len_mono.comp m).countable_not_continuousAt.mono
  intro s hs hc
  apply hs
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have e (t : ℝ) : dist (D.leader t) (D.leader s) =
      |len (D.leader t) - len (D.leader s)| := by
    rcases le_total t s with k | k
    · rw [dist_rank_of_le (m k), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (len_mono (m k)))]
    · rw [dist_comm, dist_rank_of_le (m k), abs_of_nonneg (sub_nonneg.mpr (len_mono (m k)))]
  simp only [e]
  simpa [Function.comp_def] using (hc.tendsto.sub_const (len (D.leader s))).abs

private theorem uniqueOpt (h : D.Good) {X : L} {s : ℝ}
    (hs : ContinuousAt D.leader s) (hX : D.Opt s X) : X = D.leader s := by
  refine le_antisymm (le_sSup (s := {U | D.Opt s U}) hX) ?_
  exact le_of_tendsto (hs.continuousWithinAt (s := Iio s)).tendsto
    (eventually_nhdsWithin_of_forall fun t ht => optMono h (optLeader h t) hX ht)

private theorem stable (h : D.Good) {s : ℝ} (hs : ContinuousAt D.leader s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X : L, D.Small X → D.value s - (D.deg X + s * len X) < δ →
      dist X (D.leader s) < ε := by
  have hp : 0 < ε / 4 := by linarith
  have near := Metric.tendsto_nhds.mp hs.tendsto (ε / 4) hp
  obtain ⟨a, ha, da⟩ := (eventually_mem_nhdsWithin (a := s) (s := Iio s) |>.and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b, hb, db⟩ := (eventually_mem_nhdsWithin (a := s) (s := Ioi s) |>.and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  change a < s at ha
  change s < b at hb
  refine ⟨min ((s-a) * (ε/4)) ((b-s) * (ε/4)),
    lt_min (mul_pos (sub_pos.mpr ha) hp) (mul_pos (sub_pos.mpr hb) hp), ?_⟩
  intro X hX hx
  have oa := optLeader h a
  have ob := optLeader h b
  have left := gapBound h oa.1 hX a s
  have right := gapBound h hX ob.1 s b
  rw [oa.2, sub_self, zero_add] at left
  rw [ob.2, sub_self, add_zero] at right
  have ga := (mul_lt_mul_iff_right₀ (sub_pos.mpr ha)).mp
    (left.trans_lt (lt_min_iff.mp hx).1)
  have gb := (mul_lt_mul_iff_right₀ (sub_pos.mpr hb)).mp
    (right.trans_lt (lt_min_iff.mp hx).2)
  have ka := (gap_le_dist (D.leader s) (D.leader a)).trans_lt ((dist_comm (D.leader s) (D.leader a)).trans_lt da)
  have kb := (gap_le_dist (D.leader b) (D.leader s)).trans_lt db
  rw [dist_eq_d1, d1]
  linarith only [ga, gb, ka, kb, gap_triangle X (D.leader b) (D.leader s),
    gap_triangle (D.leader s) (D.leader a) X]

end

section
variable {X : Type 1} [Flags X] {x : X}

private theorem fine (hx : Capped x) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Ops.Paving x, p.mesh ≤ ε := by
  obtain ⟨a, b, hab⟩ := hx.cap
  obtain ⟨g, gl, gr, gm, reg⟩ := Levels.exists_uniform
    (show a ≤ max a b + 1 by linarith [le_max_left a b]) he
  refine ⟨⟨g, hab.cut_top gl.le, hab.cut_bot ?_, reg⟩, gm⟩
  rw [gr]
  linarith [le_max_right a b]

private theorem cap (p : Ops.Paving x) : InCap p.grid.lo p.grid.hi x := by
  refine ⟨anchor_le_iff.mpr p.top, le_anchor_iff.mpr fun t ht => ?_⟩
  exact le_bot_iff.mp ((antitone_cut x ht.le).trans_eq p.bot)

private theorem nested (p : Ops.Paving x) (i : p.Index) : p.lo i ≤ p.hi i :=
  antitone_cut x (p.grid.lt_succ i).le

private theorem massEq (p : Ops.Paving x) (i : p.Index) (W : Obj X) :
    p.mass i W = len (W ⊓ p.hi i) - len (W ⊓ p.lo i) := by
  unfold Ops.Paving.mass Ops.Paving.gr
  rw [← gap_eq_sup, gap_eq, inf_assoc, inf_eq_right.mpr (nested p i)]

private theorem through (p : Ops.Paving x) (W : Obj X) (F : Obj X → ℝ) (z : F ⊥ = 0) :
    (∑ i, (F (W ⊓ p.hi i) - F (W ⊓ p.lo i))) = F W := by
  have k := sum_steps (fun j : Fin (p.grid.n + 1) => F (W ⊓ p.chain j))
  have t : p.chain 0 = ⊤ := p.top
  have b : p.chain (Fin.last _) = ⊥ := p.bot
  simp only [t, b, inf_top_eq, inf_bot_eq, z, sub_zero] at k
  exact k

private theorem pairLower (p : Ops.Paving x) (W : Obj X) :
    pair p.lower (ind W) = ∑ i, p.left i * p.mass i W := by
  let A (j : Fin (p.grid.n + 1)) := p.grid j * len (W ⊓ p.chain j)
  have tel : (∑ i : p.Index, (A i.castSucc - A i.succ)) = p.grid.lo * len W := by
    rw [sum_steps A]
    have t : p.chain 0 = ⊤ := p.top
    have b : p.chain (Fin.last _) = ⊥ := p.bot
    simp only [A, t, b, inf_top_eq, inf_bot_eq, len_bot, mul_zero, sub_zero, Levels.val_zero]
  change pair (p.grid.round x) (ind W) = _
  rw [(p.grid.supports_round x).pair_ind_eq W, ← tel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [p.grid.cut_round, massEq, inf_comm (cut x (p.grid i.succ)) W]
  unfold A Levels.jump Ops.Paving.left Ops.Paving.hi Ops.Paving.lo Ops.Paving.chain
  ring

private theorem pairUpper (p : Ops.Paving x) (W : Obj X) :
    pair p.upper (ind W) = ∑ i, p.right i * p.mass i W := by
  have totalMass : (∑ i, p.mass i W) = len W := by
    simp only [massEq]
    exact through p W len len_bot
  unfold Ops.Paving.upper
  rw [pair_shift_left, len_ind, pairLower, ← totalMass, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have k : p.right i - p.left i = p.mesh := p.regular i
  rw [← add_mul, show p.left i + p.mesh = p.right i by linarith]

variable {D E : Delay (Obj X)} {W : Obj X}

private theorem sumGr (h : D.Good) (hbot : D.deg ⊥ = 0) (p : Ops.Paving x)
    (chain : ∀ i, D.Small (p.chain i)) (hW : D.Small W) :
    D.deg W ≤ ∑ i, (D.deg (p.gr i W) - D.deg (p.lo i)) := by
  rw [← through p W D.deg hbot]
  refine Finset.sum_le_sum fun i _ => ?_
  have k := h.super (h.inf hW (chain i.castSucc)) (chain i.succ)
  change D.deg (W ⊓ p.hi i) + D.deg (p.lo i) ≤
    D.deg ((W ⊓ p.hi i) ⊓ p.lo i) + D.deg (p.gr i W) at k
  rw [inf_assoc, inf_eq_right.mpr (nested p i)] at k
  linarith only [k]

private theorem cutOpt (h : D.AtPrice x) (t : ℝ) : D.Opt (-t) (cut x t) := by
  rw [h.cut_eq]
  exact optLeader h.toGood _

private theorem upperBound (h : D.AtPrice x) (p : Ops.Paving x) (hW : D.Small W) :
    D.deg W ≤ pair p.upper (ind W) := by
  have chain (j) : D.Small (p.chain j) := (cutOpt h (p.grid j)).1
  rw [pairUpper]
  refine (sumGr h.toGood h.deg_bot p chain hW).trans (Finset.sum_le_sum fun i _ => ?_)
  have small : D.Small (p.gr i W) :=
    h.sup (h.inf hW (chain i.castSucc)) (chain i.succ)
  have ho : D.Opt (-(p.right i)) (p.lo i) := cutOpt h (p.right i)
  unfold Ops.Paving.mass
  linarith only [h.bound small (-(p.right i)), ho.2]

private theorem lowerBound (h : D.AtPrice x) (p : Ops.Paving x) {s : ℝ}
    (hW : D.Opt s W) : pair p.lower (ind W) ≤ D.deg W := by
  rw [pairLower, ← through p W D.deg h.deg_bot]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [massEq]
  have ho : D.Opt (-(p.left i)) (p.hi i) := cutOpt h (p.left i)
  have small : D.Small (W ⊓ p.lo i) := h.inf hW.1 (cutOpt h (p.right i)).1
  rcases lt_or_ge (-(p.left i)) s with lt | ge
  · rw [inf_eq_right.mpr (optMono h.toGood ho hW lt)]
    linarith only [h.bound small (-(p.left i)), ho.2]
  · have le : W ≤ p.hi i := by
      rcases ge.eq_or_lt with eq | lt
      · have e : p.hi i = D.leader (-(p.left i)) := h.cut_eq (p.left i)
        rw [e, ← eq]
        exact le_sSup (s := {U | D.Opt s U}) hW
      · exact optMono h.toGood hW ho lt
    rw [inf_eq_left.mpr le]
    have k := mul_le_mul_of_nonneg_right ge
      (sub_nonneg.mpr (len_mono (show W ⊓ p.lo i ≤ W from inf_le_left)))
    linarith only [k, h.bound small s, hW.2]

private theorem squeezeMesh {a b c : ℝ} (hc : 0 ≤ c)
    (k : ∀ p : Ops.Paving x, a ≤ b + p.mesh * c) (hx : Capped x) : a ≤ b := by
  have lim : Tendsto (fun r : ℝ => b + r * c) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    have z : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (z.mul_const c).const_add b
  apply ge_of_tendsto lim
  apply eventually_nhdsWithin_of_forall
  intro r hr
  obtain ⟨p, hp⟩ := fine hx (ε := r) hr
  exact (k p).trans (add_le_add_right (mul_le_mul_of_nonneg_right hp hc) _)

private theorem support (h : D.AtPrice x) (hW : D.Small W) :
    D.deg W ≤ pair x (ind W) := by
  refine squeezeMesh (len_nonneg W) (fun p => ?_) h.capped
  have k := upperBound h p hW
  unfold Ops.Paving.upper at k
  rw [pair_shift_left, len_ind] at k
  exact k.trans (add_le_add_left (pair_mono_left (p.grid.round_le (cap p).1)
    (ind_nonneg W)) _)

private theorem pairOpt (h : D.AtPrice x) {s : ℝ} (hW : D.Opt s W) :
    D.deg W = pair x (ind W) := by
  refine le_antisymm (support h hW.1) (squeezeMesh (len_nonneg W) (fun p => ?_) h.capped)
  have k : pair x (ind W) ≤ pair (shift p.lower p.mesh) (ind W) :=
    pair_mono_left (p.grid.le_shift_round (cap p).2) (ind_nonneg W)
  rw [pair_shift_left, len_ind] at k
  exact k.trans (add_le_add_left (lowerBound h p hW) _)

private theorem pairCut (h : D.AtPrice x) (t : ℝ) :
    D.deg (cut x t) = pair x (ind (cut x t)) := pairOpt h (cutOpt h t)

private theorem topDegree (h : D.AtPrice x) : D.deg ⊤ = len x := by
  obtain ⟨a, b, k⟩ := h.capped.cap
  have e := pairCut h a
  rw [k.cut_top le_rfl, ind_top, pair_anchor, one_mul] at e
  exact e

private theorem comparePrices {y : X} (h : D.AtPrice x) (k : E.AtPrice y) (a b : ℝ)
    (small : ∀ U, D.Small U ↔ E.Small U)
    (inc : ∀ ⦃U V : Obj X⦄, D.Small U → D.Small V → U ≤ V →
      D.deg V + a * len V - (D.deg U + a * len U) ≤
      E.deg V + b * len V - (E.deg U + b * len U)) :
    shift x a ≤ shift y b := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_shift, cut_shift, h.cut_eq, k.cut_eq]
  let U := D.leader (-(t - a))
  let V := E.leader (-(t - b))
  have du : D.Opt (-(t - a)) U := optLeader h.toGood _
  have ev : E.Opt (-(t - b)) V := optLeader k.toGood _
  have dv := (small V).mpr ev.1
  have ds := h.sup du.1 dv
  have es := (small _).mp ds
  have hv : (t-a) * (len (U ⊓ V) + len (U ⊔ V)) = (t-a) * (len U + len V) := by
    rw [len_val]
  have dinc : 0 ≤ D.deg (U ⊔ V) - D.deg V - (t-a) * (len (U ⊔ V) - len V) := by
    linarith only [hv, du.2, h.super du.1 dv, h.bound (h.inf du.1 dv) (-(t-a))]
  have opt : E.Opt (-(t-b)) (U ⊔ V) := by
    refine ⟨es, le_antisymm (k.bound es _) ?_⟩
    linarith only [ev.2, dinc, inc dv ds le_sup_right]
  exact (show U ≤ U ⊔ V from le_sup_left).trans
    (le_sSup (s := {Z | E.Opt (-(t-b)) Z}) opt)

private theorem congrPrices {y : X} (h : D.AtPrice x) (k : E.AtPrice y) (a b : ℝ)
    (small : ∀ U, D.Small U ↔ E.Small U)
    (eqn : ∀ ⦃U : Obj X⦄, D.Small U → D.deg U + a * len U = E.deg U + b * len U) :
    shift x a = shift y b := by
  apply le_antisymm
  · apply comparePrices h k a b small
    intro U V hu hv _
    rw [eqn hu, eqn hv]
  · apply comparePrices k h b a (fun U => (small U).symm)
    intro U V hu hv _
    rw [eqn ((small U).mpr hu), eqn ((small V).mpr hv)]

private theorem makePrice (h : D.Good) (z : D.deg ⊥ = 0) {a b : ℝ}
    (ha : D.Opt a ⊥) (hb : D.Opt b ⊤) :
    D.AtPrice (assemble X fun t => D.leader (-t)) := by
  let f := fun t : ℝ => D.leader (-t)
  have anti : Antitone f := fun _ _ ht => leaderMono h (neg_le_neg ht)
  have left (t : ℝ) : ContinuousWithinAt f (Iic t) t := by
    apply continuousWithinAt_Iio_iff_Iic.mp
    exact (leaderRight h (-t)).comp tendsto_neg_nhdsLT
  have top (t : ℝ) (ht : t ≤ -b) : f t = ⊤ := by
    have le : (⊤ : Obj X) ≤ D.leader b := le_sSup (s := {U | D.Opt b U}) hb
    exact top_le_iff.mp (le.trans (leaderMono h (show b ≤ -t by linarith)))
  have bot (t : ℝ) (ht : -a < t) : f t = ⊥ :=
    le_bot_iff.mp (optMono h (optLeader h (-t)) ha (by linarith))
  have fil : IsFil f := isFil_bounded (X := X) f anti left (-b) (-a) top bot
  have eq : cut (assemble X f) = f := cut_assemble fil
  refine ⟨h, ⟨-b, -a, anchor_le_iff.mpr ?_, le_anchor_iff.mpr ?_⟩, congrFun eq, z⟩
  · exact (congrFun eq (-b)).trans (top _ le_rfl)
  · exact fun t ht => (congrFun eq t).trans (bot t ht)

end
end Conjectures.Bsd.ShaPackF.HNProof

open Conjectures.Bsd.ShaPackF.HNProof

theorem Conjectures.Bsd.ClosureShaDelayHnTheory : (Conjectures.Bsd.ShaPackF.Delay.HNTheory.{1}) := by
  exact {
    good_gap_le := @gapBound
    good_opt_mono := @optMono
    good_right_limit := @rightLimit
    good_opt_leader := @optLeader
    good_mono := @leaderMono
    good_right := @leaderRight
    good_countable := @leaderCountable
    good_eq_of_continuousAt := @uniqueOpt
    good_stable := @stable
    le_sum_gr := fun h z p chain hw => sumGr h z p chain hw
    atPrice_le_upper := fun h p hw => upperBound h p hw
    atPrice_lower_le := by
      intro X inst D x W h p s hw
      exact lowerBound h p hw
    atPrice_support := fun h hw => support h hw
    atPrice_eq_pair := by
      intro X inst D x W h s hw
      exact pairOpt h hw
    atPrice_eq_pair_cut := fun h t => pairCut h t
    atPrice_deg_top := fun h => topDegree h
    atPrice_compare := fun h k a b small inc => comparePrices h k a b small inc
    atPrice_congr := fun h k a b small eqn => congrPrices h k a b small eqn
    good_atPrice := @makePrice
  }
