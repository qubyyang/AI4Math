import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB

open Filter MeasureTheory Set
open Conjectures.Bsd.ErUpperMegaB
open Conjectures.Bsd.ErUpperMegaB.DirSeries
open Conjectures.Bsd.ErUpperMegaB.Zeta
open scoped Interval

theorem Conjectures.Cuts.Refute12f19224c73147ad541fba2b : ¬ (Conjectures.Bsd.ErUpperMegaB.Zeta.ExplicitPsiTheory) := by
  classical
  intro h
  letI : ExplicitPsiTheory := h
  letI : IsGalois ℚ ℚ := IsGalois.self ℚ
  have hm := ExplicitPsiTheory.ramps_moment ℚ 1 (by decide)
  have hp : ∀ᶠ t : ℝ in atTop, 0 < Real.exp (-t) * psi ℚ t :=
    (ExplicitPsiTheory.psi_limit ℚ).eventually (eventually_gt_nhds zero_lt_one)
  have hlog (p : Nat.Primes) : 0 ≤ PNT.logp p :=
    Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have hv (q : PP) : 0 ≤ von ℚ q := by
    apply mul_nonneg _ (hlog q.p)
    unfold coeff
    split <;> positivity
  have ha (q : PP) : Real.exp (-q.y) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (hlog q.p))
  have hnonzero : ∃ q : PP, 0 < von ℚ q := by
    by_contra! hn
    have hz (q : PP) : von ℚ q = 0 := le_antisymm (hn q) (hv q)
    obtain ⟨t, ht⟩ := hp.exists
    simp [psi, hz] at ht
  let F (q : PP) (x : ℝ) := x * (von ℚ q * max (Real.exp (-q.y) - x) 0)
  have hc (q : PP) : Continuous (F q) := by
    unfold F
    fun_prop
  have hsum (x : ℝ) (hx : 0 < x) : Summable (fun q => F q x) := by
    obtain ⟨t, ht, htpos⟩ := ((eventually_ge_atTop (-Real.log x)).and hp).exists
    have hs : Summable (fun q : PP => if q.y ≤ t then von ℚ q else 0) := by
      by_contra hn
      unfold psi at htpos
      rw [tsum_eq_zero_of_not_summable hn, mul_zero] at htpos
      exact (lt_irrefl _ htpos)
    refine Summable.mul_left x (Summable.of_nonneg_of_le
      (fun q => mul_nonneg (hv q) (le_max_right _ _)) ?_ hs)
    intro q
    by_cases hy : q.y ≤ t
    · rw [if_pos hy]
      exact mul_le_of_le_one_right (hv q)
        (max_le ((sub_le_self _ hx.le).trans (ha q)) zero_le_one)
    · have he : Real.exp (-q.y) ≤ x := by
        calc
          _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith [lt_of_not_ge hy])
          _ = x := Real.exp_log hx
      rw [if_neg hy, max_eq_right (sub_nonpos.mpr he), mul_zero]
  have hcont : ContinuousOn (fun x : ℝ => x * ramps ℚ x) (Icc 0 1) := by
    simpa only [pow_one, ← Complex.ofReal_mul, Complex.ofReal_re] using
      Complex.continuous_re.comp_continuousOn' hm.cont
  have htotal : (fun x : ℝ => ∑' q, F q x) = (fun x => x * ramps ℚ x) := by
    funext x
    simp only [F, ramps, tsum_mul_left]
  have hint : HasSum (fun q => ∫ x in (0 : ℝ)..1, F q x)
      (∫ x in (0 : ℝ)..1, x * ramps ℚ x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := F) (f := fun x => x * ramps ℚ x) F
      (fun q => (hc q).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro q
      filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      exact le_of_eq (Real.norm_of_nonneg
        (mul_nonneg hx.1.le (mul_nonneg (hv q) (le_max_right _ _))))
    · filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      exact hsum x hx.1
    · rw [htotal]
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    · filter_upwards with x hx
      rw [uIoc_of_le zero_le_one] at hx
      simpa only [F, tsum_mul_left, ramps] using (hsum x hx.1).hasSum
  let w (q : PP) := von ℚ q * Real.exp (-q.y) ^ 3
  have hterm : (fun q => 6 * ∫ x in (0 : ℝ)..1, F q x) = w := by
    funext q
    let a := Real.exp (-q.y)
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have ha1 : a ≤ 1 := ha q
    have hleft : (∫ x in (0 : ℝ)..a, F q x) =
        ∫ x in (0 : ℝ)..a, von ℚ q * (a * x - x ^ 2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha0]
      intro x hx
      change x * (von ℚ q * max (a - x) 0) = _
      rw [max_eq_left (sub_nonneg.mpr hx.2)]
      ring
    have hright : (∫ x in a..1, F q x) = ∫ _x in a..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha1]
      intro x hx
      change x * (von ℚ q * max (a - x) 0) = 0
      rw [max_eq_right (sub_nonpos.mpr hx.1), mul_zero, mul_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hc q).intervalIntegrable 0 a) ((hc q).intervalIntegrable a 1),
      hleft, hright, intervalIntegral.integral_const, smul_zero, add_zero,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (show IntervalIntegrable (fun x : ℝ => a * x) volume 0 a from
          (continuous_const.mul continuous_id).intervalIntegrable _ _)
        (show IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 a from
          (continuous_id.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    unfold w
    dsimp only [a]
    norm_num <;> ring
  have hw := hint.mul_left (6 : ℝ)
  rw [hterm] at hw
  have hval : (∫ x in (0 : ℝ)..1, x * ramps ℚ x) = ∑' q, w q := by
    apply Complex.ofReal_injective
    have he := hm.val
    simp only [pow_one, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal,
      Nat.cast_one] at he
    rw [he, Complex.ofReal_tsum]
    unfold pitch total
    apply tsum_congr
    intro q
    unfold term w
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
      Complex.ofReal_neg, ← Complex.exp_nat_mul]
    congr 2
    norm_num <;> ring
  obtain ⟨q, hq⟩ := hnonzero
  have hpos : 0 < ∑' i, w i :=
    hw.summable.tsum_pos (fun i => mul_nonneg (hv i) (pow_nonneg (Real.exp_pos _).le _))
      q (mul_pos hq (pow_pos (Real.exp_pos _) _))
  linarith [hw.tsum_eq]
