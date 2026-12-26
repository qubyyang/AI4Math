import Mathlib
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound
import Conjectures.Bsd.ClosureHwLegalSpanKernelSupport
import Conjectures.Bsd.ClosureHwStepAggregationCauchy

noncomputable section
open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open ClosureHwGaussianRewardBlemishBoundAux

namespace BandSplitRewardAux

open scoped Classical in
private lemma restrict_weight (T : Finset PPIdx) (A : Set PPIdx) :
    (∑ q ∈ T, A.indicator weight q) =
      ∑ q ∈ T.filter (fun q => q ∈ A), weight q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : q ∈ A
  · rw [Set.indicator_of_mem h, ite_eq_left h]
  · rw [Set.indicator_of_notMem h, ite_eq_right h]

open scoped Classical in
private lemma restrict_far (T : Finset PPIdx) (S : Set Nat.Primes) (B : ℝ) :
    (∑ q ∈ T, Set.indicator {x | x.1 ∈ S ∧ B < shift x} weight q) =
      ∑ q ∈ T.filter (fun q => q.1 ∈ S ∧ B < shift q), weight q := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.1 ∈ S ∧ B < shift q
  · rw [ite_eq_left h]
    apply Set.indicator_of_mem
    exact h
  · rw [ite_eq_right h]
    apply Set.indicator_of_notMem
    exact h

private lemma total_weight (S : Set Nat.Primes) (h : KernelFacts S) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X →
      (∑ q ∈ (finite_shift_le X).toFinset, Set.indicator {x | x.1 ∈ S} weight q) ≤
        C * (X + 1) * exp ((X + 1) / 2) := by
  classical
  obtain ⟨C, hC, hmass⟩ := h.patch_mass
  refine ⟨C, hC, ?_⟩
  intro X hX
  let T := (finite_shift_le X).toFinset.filter (fun q => q ∈ {x : PPIdx | x.1 ∈ S})
  let bins := Finset.range (⌊X⌋₊ + 1)
  let bin := fun q : PPIdx => ⌊shift q⌋₊
  have hmem (q : PPIdx) (hq : q ∈ T) : shift q ≤ X ∧ q.1 ∈ S := by
    obtain ⟨hx, hs⟩ := Finset.mem_filter.mp hq
    exact ⟨(Set.Finite.mem_toFinset (finite_shift_le X)).mp hx, hs⟩
  have hmap : ∀ q ∈ T, bin q ∈ bins := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hmem q hq).1))
  rw [restrict_weight]
  change (∑ q ∈ T, weight q) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap weight]
  calc
    _ ≤ ∑ _i ∈ bins, C * exp ((X + 1) / 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiX : (i : ℝ) ≤ X := by
        have hi' : i ≤ ⌊X⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact (Nat.cast_le.mpr hi').trans (Nat.floor_le hX)
      have hsub : T.filter (fun q => bin q = i) ⊆ patch S i := by
        intro q hq
        obtain ⟨ht, he⟩ := Finset.mem_filter.mp hq
        have hs := (hmem q ht).2
        subst i
        unfold patch
        rw [Set.Finite.mem_toFinset]
        refine ⟨hs, abs_le.mpr ?_⟩
        have hp := (logp_pos q.1).le.trans (logp_le_shift q)
        dsimp [bin]
        constructor <;> linarith [Nat.floor_le hp, Nat.lt_floor_add_one (shift q)]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun q _ _ => (weight_pos q).le)).trans ((hmass i).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
    _ = C * ((⌊X⌋₊ : ℝ) + 1) * exp ((X + 1) / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [bins, Finset.card_range, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (Nat.floor_le hX) (le_refl (1 : ℝ))) hC.le)
      (exp_pos _).le

-- The endpoint argument of ClosureHwStepAggregationCauchy with arbitrary coefficients.
private lemma band_step_eq {J : Type} (a b : Step J)
    (hq : a.q = b.q) (hl : a.low = b.low) (hh : a.high = b.high) : a = b := by
  cases a
  cases b
  congr

private lemma band_endpoint_bound {J E : Type} [Fintype J]
    (slot : J → Strip) (T : Finset E) (M : E → Set ℝ)
    (hd : Set.PairwiseDisjoint (↑T : Set E) M)
    (hm : ∀ a, MeasurableSet (M a)) (hf : ∀ a, volume (M a) ≠ ⊤)
    (g : E → J) (d : ℝ) (hsub : ∀ a ∈ T, ∀ x ∈ M a, x + d ∈ (slot (g a)).band)
    (c : J → ℝ) :
    (∑ a ∈ T, c (g a) ^ 2 * (volume (M a)).toReal) ≤
      ∑ j, c j ^ 2 * (slot j).ℓ := by
  classical
  rw [← Finset.sum_fiberwise T g (fun a => c (g a) ^ 2 * (volume (M a)).toReal)]
  refine Finset.sum_le_sum fun j _ => ?_
  let F := T.filter (fun a => g a = j)
  have hdis : Set.PairwiseDisjoint (↑F : Set E) M := by
    intro a ha b hb hab
    exact hd (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hu := measureReal_biUnion_finset (μ := volume) hdis
    (fun a _ => hm a) (fun a _ => hf a)
  simp only [measureReal_def] at hu
  have hinc : (⋃ a ∈ F, M a) ⊆ (fun x : ℝ => x + d) ⁻¹' (slot j).band := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hat, haj⟩ := Finset.mem_filter.mp ha
    rw [← haj]
    exact hsub a hat x hxa
  have hv := measure_mono (μ := volume) hinc
  rw [measure_preimage_add_right] at hv
  have hfin : volume (slot j).band ≠ ⊤ := by
    rw [Strip.band, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  calc
    _ = c j ^ 2 * ∑ a ∈ F, (volume (M a)).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ ≤ c j ^ 2 * (slot j).ℓ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [← hu, ← ClosureHwLegalSpanKernelSupportAux.band_volume_toReal]
      exact ENNReal.toReal_mono hfin hv

private lemma band_cauchy {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {S : Set Nat.Primes} (hL : L.Legal S) (q0 : PPIdx) (u : I × Bool → ℝ) :
    (∑ a ∈ Finset.univ.filter (fun a => (L.step a).q = q0),
      u (L.step a).low * u (L.step a).high *
        (volume ((L.slot (L.step a).low).meet (L.slot (L.step a).high) (L.step a).q)).toReal) ≤
      ∑ j, u j ^ 2 * (L.slot j).ℓ := by
  classical
  let T := Finset.univ.filter (fun a => (L.step a).q = q0)
  let lo := fun a => (L.step a).low
  let hi := fun a => (L.step a).high
  let M := fun a => (L.slot (lo a)).meet (L.slot (hi a)) (L.step a).q
  have hq : ∀ a ∈ T, (L.step a).q = q0 := fun _ ha => (Finset.mem_filter.mp ha).2
  have hhi : ∀ a ∈ T, ∀ x ∈ M a, x + shift q0 ∈ (L.slot (hi a)).band := by
    intro a ha x hx
    rw [← hq a ha]
    exact hx.2
  have hlo : ∀ a ∈ T, ∀ x ∈ M a, x + 0 ∈ (L.slot (lo a)).band := by
    intro a _ x hx
    rw [add_zero]
    exact hx.1
  have hd : Set.PairwiseDisjoint (↑T : Set E) M := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    apply hab
    apply hL.injective
    exact band_step_eq _ _ ((hq a ha).trans (hq b hb).symm)
      (hL.separate (lo a) (lo b) x hxa.1 hxb.1)
      (hL.separate (hi a) (hi b) _ (hhi a ha x hxa) (hhi b hb x hxb))
  have hm : ∀ a, MeasurableSet (M a) := by
    intro a
    unfold M
    rw [ClosureHwMeetKernelExactAux.meet_eq_Ioc]
    exact measurableSet_Ioc
  have hf : ∀ a, volume (M a) ≠ ⊤ := by
    intro a
    unfold M
    rw [ClosureHwMeetKernelExactAux.meet_eq_Ioc, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have bound (c : I × Bool → ℝ) :
      (∑ a ∈ T, c (lo a) * c (hi a) * (volume (M a)).toReal) ≤
        ∑ j, c j ^ 2 * (L.slot j).ℓ := by
    have hl := band_endpoint_bound L.slot T M hd hm hf lo 0 hlo c
    have hh := band_endpoint_bound L.slot T M hd hm hf hi (shift q0) hhi c
    have hsum := add_le_add hl hh
    rw [← Finset.sum_add_distrib] at hsum
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
    rw [Finset.mul_sum, two_mul (∑ j, c j ^ 2 * (L.slot j).ℓ)]
    refine le_trans (Finset.sum_le_sum ?_) hsum
    intro a _
    rw [← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    nlinarith only [sq_nonneg (c (lo a) - c (hi a))]
  exact bound u

private def coeff (s : Strip) := s.m * s.b

private lemma coeff_pos (s : Strip) : 0 < coeff s :=
  mul_pos s.weight (strip_b_pos s)

private def overlap (s t : Strip) (q : PPIdx) :=
  (volume (s.meet t q)).toReal

private def costTerm (s t : Strip) (q : PPIdx) :=
  coeff s * coeff t * overlap s t q

private lemma integral_bound (s t : Strip) (q : PPIdx) (d : Recipe) :
    (∫ x in s.meet t q, s.f x * t.f (x + shift q) *
        (s.bankAt x * t.bankAt (x + shift q))) +
      (2 + 2 * (d.η ^ 2 / 3)) * (∫ x in s.meet t q, s.f x * t.f (x + shift q)) ≤
      2 * costTerm s t q := by
  have hk := Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1 s t q
  have hc : 2 + 2 * (d.η ^ 2 / 3) ≤ s.b * t.b := by
    have hs : 2 ≤ s.b := by linarith [s.bank, s.clip]
    have ht : 2 ≤ t.b := by linarith [t.bank, t.clip]
    have hb := mul_le_mul hs ht (by norm_num) (strip_b_pos s).le
    nlinarith [d.jitter, d.small]
  rw [two_mul (costTerm s t q)]
  apply add_le_add
  · unfold costTerm coeff overlap
    rw [← mul_assoc (s.m * s.b) t.m t.b]
    exact hk.1
  · refine (mul_le_mul_of_nonneg_left hk.2.1 (by positivity :
        0 ≤ 2 + 2 * (d.η ^ 2 / 3))).trans ?_
    have hnn : 0 ≤ s.m * t.m * (volume (s.meet t q)).toReal :=
      mul_nonneg (mul_pos s.weight t.weight).le ENNReal.toReal_nonneg
    refine (mul_le_mul_of_nonneg_right hc hnn).trans (le_of_eq ?_)
    unfold costTerm coeff overlap
    ring

private lemma far_sum {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {S : Set Nat.Primes} (hL : L.Legal S) (q : PPIdx)
    (hq : logp L.ret.p + 1 < shift q) :
    (∑ a ∈ Finset.univ.filter (fun a => (L.step a).q = q),
      costTerm (L.slot (L.step a).low) (L.slot (L.step a).high) (L.step a).q) ≤
        2 * exp (-L.ret.gap / 2) * (layoutBlemish L / 32) := by
  classical
  let u := fun j : I × Bool => coeff (L.slot (j.1, false))
  let r := exp (-L.ret.gap / 2)
  have hr : 0 < r := exp_pos _
  have hg := ClosureHwLegalSpanKernelSupportAux.gap_nonneg L.ret
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpair (i : I) : coeff (L.slot (i, true)) = r * coeff (L.slot (i, false)) := by
    unfold coeff
    rw [(hL.pairs i).m, (hL.pairs i).b]
    dsimp [r]
    ring
  have hhigh (j : I × Bool) :
      (L.slot j).x ≤ (L.slot (j.1, false)).x ∧ coeff (L.slot j) ≤ u j := by
    rcases j with ⟨i, b⟩
    cases b
    · exact ⟨le_rfl, le_rfl⟩
    · change (L.slot (i, true)).x ≤ (L.slot (i, false)).x ∧
        coeff (L.slot (i, true)) ≤ coeff (L.slot (i, false))
      rw [(hL.pairs i).x, hpair]
      exact ⟨by linarith, mul_le_of_le_one_left (coeff_pos _).le hr1⟩
  have hterm (j k : I × Bool) :
      costTerm (L.slot j) (L.slot k) q ≤
        r * (u j * u k * overlap (L.slot j) (L.slot k) q) := by
    unfold costTerm
    have hv : 0 ≤ overlap (L.slot j) (L.slot k) q := ENNReal.toReal_nonneg
    rcases hv.eq_or_lt with hz | hp
    · simp only [← hz, mul_zero, le_refl]
    have hl : coeff (L.slot j) = r * u j := by
      rcases j with ⟨i, b⟩
      cases b
      · have hs := ((Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.2.1
          (L.slot (i, false)) (L.slot k) q).2.2.2 hp).1
        linarith only [hs, hq, (hhigh k).1, hL.span k.1 i,
          (L.slot (k.1, false)).pos, (L.slot k).short]
      · exact hpair i
    rw [hl, ← mul_assoc r (u j * u k), ← mul_assoc r (u j)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hhigh k).2 (mul_pos hr (coeff_pos _)).le) hv
  have hu : (∑ j, u j ^ 2 * (L.slot j).ℓ) ≤
      2 * (∑ j, coeff (L.slot j) ^ 2 * (L.slot j).ℓ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Fintype.sum_bool, Fintype.sum_bool]
    dsimp only [u]
    rw [(hL.pairs i).ℓ]
    linarith only [mul_nonneg (sq_nonneg (coeff (L.slot (i, true))))
      (L.slot (i, false)).pos.le]
  calc
    _ ≤ r * ∑ a ∈ Finset.univ.filter (fun a => (L.step a).q = q),
          u (L.step a).low * u (L.step a).high *
            overlap (L.slot (L.step a).low) (L.slot (L.step a).high) (L.step a).q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
      exact hterm _ _
    _ ≤ r * (2 * (layoutBlemish L / 32)) := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact (band_cauchy L hL q u).trans
        (hu.trans (mul_le_mul_of_nonneg_left (coeff_sums_le L).1 (by norm_num)))
    _ = _ := by dsimp [r]; ring

private lemma split_bound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Tracks S θ)
    (hR : ∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
      volume.prod (gauss.prod gauss))
    {I E : Type} [Fintype I] [Fintype E] (L : Layout I E) (hL : L.Legal S) (χ : Color) :
    L.reward R χ ≤
      ((∑ q ∈ (finite_shift_le (logp L.ret.p + 1)).toFinset,
        Set.indicator {x | x.1 ∈ S} weight q) +
       2 * exp (-L.ret.gap / 2) *
        (∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
          Set.indicator {x | x.1 ∈ S ∧ logp L.ret.p + 1 < shift x} weight q)) *
        (layoutBlemish L / 16) := by
  classical
  obtain ⟨R0, hR0, -, hlayout⟩ := Conjectures.Bsd.ClosureHwGaussianRewardStepSum S θ
  rw [reward_eq_of_rail_mu R R0 hR hR0 L hL χ]
  have hsteps : ∀ a, (L.step a).q.1 ∈ S := fun a => (hL.edges a).1
  have hupper := (hlayout L χ hsteps).2.2.1
  let idx := fun a => (L.step a).q
  let val := fun a => costTerm (L.slot (L.step a).low) (L.slot (L.step a).high) (idx a)
  let term := fun a => weight (idx a) * (2 * val a)
  have hreward : L.reward R0 χ ≤ ∑ a, term a := by
    refine hupper.trans (Finset.sum_le_sum fun a _ => ?_)
    exact mul_le_mul_of_nonneg_left
      (integral_bound (L.slot (L.step a).low) (L.slot (L.step a).high) (idx a) L.d)
      (weight_pos _).le
  let N := (finite_shift_le (logp L.ret.p + 1)).toFinset.filter
    (fun q => q ∈ {x : PPIdx | x.1 ∈ S})
  let D := (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset.filter
    (fun q => q.1 ∈ S ∧ logp L.ret.p + 1 < shift q)
  have hdis : Disjoint N D := by
    apply Finset.disjoint_left.mpr
    intro q hn hd
    have hx : shift q ≤ logp L.ret.p + 1 :=
      (Set.Finite.mem_toFinset (finite_shift_le _)).mp (Finset.mem_filter.mp hn).1
    have hy : q.1 ∈ S ∧ logp L.ret.p + 1 < shift q := (Finset.mem_filter.mp hd).2
    exact hy.2.not_ge hx
  have hkeep : (∑ a ∈ Finset.univ.filter (fun a => idx a ∈ N ∪ D), term a) =
      ∑ a, term a := by
    apply Finset.sum_filter_of_ne
    intro a _ ha
    apply Finset.mem_union.mpr
    rcases le_or_gt (shift (idx a)) (logp L.ret.p + 1) with hn | hd
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset (finite_shift_le _)).mpr hn, hsteps a⟩)
    have hv : 0 < overlap (L.slot (L.step a).low) (L.slot (L.step a).high) (idx a) := by
      have hnn : 0 ≤ overlap (L.slot (L.step a).low) (L.slot (L.step a).high) (idx a) :=
        ENNReal.toReal_nonneg
      refine lt_of_le_of_ne hnn ?_
      intro hz
      apply ha
      dsimp only [term, val, costTerm]
      simp only [← hz, mul_zero]
    have hs := (Conjectures.Bsd.ClosureHwLegalSpanKernelSupport.1 L S hL).2.2.2.2.2 a hv
    have hx : shift (idx a) ≤ logp L.ret.p + L.ret.gap + 1 := by
      dsimp only [idx]
      linarith only [hs]
    exact Or.inr (Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset (finite_shift_le _)).mpr hx, ⟨hsteps a, hd⟩⟩)
  let fiber := fun q => Finset.univ.filter (fun a => idx a = q)
  have hfiber (q : PPIdx) :
      (∑ a ∈ fiber q, term a) = weight q * (2 * ∑ a ∈ fiber q, val a) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have he : idx a = q := (Finset.mem_filter.mp ha).2
    change weight (idx a) * (2 * val a) = _
    rw [he]
  have hgroup : (∑ a, term a) =
      (∑ q ∈ N, ∑ a ∈ fiber q, term a) + (∑ q ∈ D, ∑ a ∈ fiber q, term a) := by
    rw [← hkeep, ← Finset.sum_fiberwise_eq_sum_filter Finset.univ (N ∪ D) idx term,
      Finset.sum_union hdis]
  rw [restrict_far, restrict_weight]
  change L.reward R0 χ ≤
    ((∑ q ∈ N, weight q) + 2 * exp (-L.ret.gap / 2) * (∑ q ∈ D, weight q)) *
      (layoutBlemish L / 16)
  apply hreward.trans
  rw [hgroup, add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  apply add_le_add
  · refine Finset.sum_le_sum fun q _ => ?_
    rw [hfiber]
    apply mul_le_mul_of_nonneg_left _ (weight_pos q).le
    have hs : (∑ a ∈ fiber q, val a) ≤ layoutBlemish L / 32 :=
      (Conjectures.Bsd.ClosureHwStepAggregationCauchy L S hL q).2.2.trans
        (coeff_sums_le L).1
    linarith only [hs]
  · refine Finset.sum_le_sum fun q hq => ?_
    have hd : q.1 ∈ S ∧ logp L.ret.p + 1 < shift q := (Finset.mem_filter.mp hq).2
    rw [hfiber]
    have hs : (∑ a ∈ fiber q, val a) ≤
        2 * exp (-L.ret.gap / 2) * (layoutBlemish L / 32) := far_sum L hL q hd.2
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)) (weight_pos q).le).trans
      (le_of_eq ?_)
    ring

end BandSplitRewardAux

open BandSplitRewardAux in
theorem Conjectures.Bsd.ClosureHwBandSplitRewardGap : ((∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le X).toFinset, Set.indicator {x | x.1 ∈ S} Conjectures.Bsd.SeedTests.Window.weight q) ≤ C * (X + 1) * Real.exp ((X + 1) / 2)) ∧ (∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ χ : Conjectures.Bsd.SeedTests.Window.Color, L.reward R χ ≤ ((∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 1)).toFinset, Set.indicator {x | x.1 ∈ S} Conjectures.Bsd.SeedTests.Window.weight q) + 2 * Real.exp (-L.ret.gap / 2) * (∑ q ∈ (Conjectures.Bsd.SeedTests.Window.finite_shift_le (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 1)).toFinset, Set.indicator {x | x.1 ∈ S ∧ Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 1 < Conjectures.Bsd.SeedTests.Window.shift x} Conjectures.Bsd.SeedTests.Window.weight q)) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ χ : Conjectures.Bsd.SeedTests.Window.Color, L.reward R χ ≤ C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16))) := by
  classical
  refine ⟨total_weight, split_bound, ?_⟩
  intro S hS
  obtain ⟨C, hC, hmass⟩ := total_weight S hS
  refine ⟨3 * C, by positivity, ?_⟩
  intro θ R hR I E _ _ L hL χ
  refine (split_bound S θ R hR L hL χ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (layoutBlemish_nonneg L) (by norm_num))
  have hg := ClosureHwLegalSpanKernelSupportAux.gap_nonneg L.ret
  have hp := logp_pos L.ret.p
  have hn := hmass (logp L.ret.p + 1) (by linarith)
  have hd := hmass (logp L.ret.p + L.ret.gap + 1) (by linarith)
  have hsub :
      (∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
        Set.indicator {x | x.1 ∈ S ∧ logp L.ret.p + 1 < shift x} weight q) ≤
      ∑ q ∈ (finite_shift_le (logp L.ret.p + L.ret.gap + 1)).toFinset,
        Set.indicator {x | x.1 ∈ S} weight q := by
    rw [restrict_far, restrict_weight]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨ht, hs⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨ht, hs.1⟩
    · exact fun q _ _ => (weight_pos q).le
  refine (add_le_add hn (mul_le_mul_of_nonneg_left (hsub.trans hd)
    (by positivity : 0 ≤ 2 * exp (-L.ret.gap / 2)))).trans ?_
  have hcancel : exp (-L.ret.gap / 2) * exp ((logp L.ret.p + L.ret.gap + 1 + 1) / 2) =
      exp ((logp L.ret.p + 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show logp L.ret.p + 1 + 1 = logp L.ret.p + 2 by ring]
  have hmono := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (show logp L.ret.p + 2 ≤ logp L.ret.p + L.ret.gap + 2 by linarith) hC.le)
    (exp_pos ((logp L.ret.p + 2) / 2)).le
  refine (add_le_add hmono (le_refl _)).trans (le_of_eq ?_)
  rw [← hcancel]
  ring
