import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsTools
import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2.Arithmetic

namespace ShortIntervalMajorArcProof

open Filter MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs
open scoped Classical Topology

noncomputable section

private def primeSum (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * θ)

private theorem phase_nat_periodic (n : ℕ) (θ : ℝ) :
    ee ((n : ℝ) * (θ + 1)) = ee ((n : ℝ) * θ) := by
  rw [mul_add, mul_one, show (n : ℝ) = ((n : ℤ) : ℝ) by simp, ee_add_int]

private theorem prime_per (N : ℕ) : Function.Periodic (primeSum N) 1 := by
  intro θ
  unfold primeSum
  simp_rw [phase_nat_periodic]

private theorem cont_sharp (N : ℕ) : Continuous (primeSum N) :=
  continuous_sum_helper _ _ fun _ _ => continuous_const.mul (continuous_ee_mul _)


private def vSum (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ee ((n : ℝ) * β)

private def coefficient (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)

private def ramSeries (Q k : ℕ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 Q, coefficient q ^ 2 *
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ee (-(k : ℝ) * ((a : ℝ) / (q : ℝ)))

private def majorCoeff (N Q k : ℕ) : ℂ :=
  ∫ θ in Set.Icc (0 : ℝ) 1 ∩ majorArcs N Q Q,
    primeSum N θ ^ 2 * ee (-(k : ℝ) * θ)

private theorem continuous_vSum (N : ℕ) : Continuous (vSum N) :=
  continuous_sum_helper _ _ fun n _ => continuous_ee_mul (n : ℝ)

private theorem norm_vSum_le (N : ℕ) (β : ℝ) : ‖vSum N β‖ ≤ (N : ℝ) := by
  unfold vSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖ee ((n : ℝ) * β)‖ := norm_sum_le _ _
    _ = _ := by simp [norm_ee, Nat.card_Icc]

private theorem norm_coefficient_le_one (q : ℕ) (hq : 1 ≤ q) : ‖coefficient q‖ ≤ 1 := by
  have ht : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  rw [coefficient, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  apply (div_le_one (by linarith)).2
  exact (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q) :
    |(ArithmeticFunction.moebius q : ℝ)| ≤ (1 : ℝ)).trans ht

private theorem norm_primeSum_le (N : ℕ) (θ : ℝ) :
    ‖primeSum N θ‖ ≤ (N : ℝ) * Real.log (N : ℝ) := by
  unfold primeSum
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
        ee ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, Real.log (N : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_Icc.mp hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log hnR (by exact_mod_cast hn'.2))
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private theorem vSum_tail (N k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ‖(∫ β in (-δ)..δ, vSum N β ^ 2 * ee (-(k : ℝ) * β)) -
        (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum N β ^ 2 * ee (-(k : ℝ) * β))‖ ≤ 1 / δ := by
  let f : ℝ → ℂ := fun β => vSum N β ^ 2 * ee (-(k : ℝ) * β)
  have hf : Continuous f := (continuous_vSum _).pow 2 |>.mul (continuous_ee_mul _)
  have he : ∀ {x : ℝ}, 0 < |x| → |x| ≤ 1 / 2 → ‖f x‖ ≤ (1 / 2) * (1 / x ^ 2) := by
    intro x hx hx'
    have hV : ‖vSum N x‖ ≤ 1 / (2 * |x|) := by
      have hs : Finset.Ioc 0 N = Finset.Icc 1 N := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      simpa only [vSum, hs, mul_comm x] using norm_sum_Ioc_ee_le 0 N hx hx'
    simp only [f, norm_mul, norm_pow, norm_ee, mul_one]
    calc
      _ ≤ (1 / (2 * |x|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV 2
      _ = (1 / 4) * (1 / x ^ 2) := by
        rw [div_pow, mul_pow, sq_abs]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hb : ∀ (g : ℝ → ℂ), Continuous g →
      (∀ x ∈ Set.Icc δ (1 / 2 : ℝ), ‖g x‖ ≤ (1 / 2) * (1 / x ^ 2)) →
      ‖∫ β in δ..(1 / 2 : ℝ), g β‖ ≤ (1 / 2) * (1 / δ) := by
    intro g hg hg'
    have hc : ContinuousOn (fun x : ℝ => (1 / 2) * (1 / x ^ 2))
        (Set.uIcc δ (1 / 2)) := by
      rw [Set.uIcc_of_le hδhalf]
      exact continuousOn_const.mul
        (continuousOn_const.div (continuousOn_pow 2) fun x hx =>
          show x ^ (2 : ℕ) ≠ 0 from pow_ne_zero 2 (hδ.trans_le hx.1).ne')
    have hh := intervalIntegral.integral_mono_on (μ := volume) hδhalf
      (hg.norm.intervalIntegrable _ _) hc.intervalIntegrable hg'
    rw [intervalIntegral.integral_const_mul] at hh
    exact (intervalIntegral.norm_integral_le_integral_norm hδhalf).trans
      (hh.trans (mul_le_mul_of_nonneg_left (integral_inv_sq_tail hδ hδhalf) (by norm_num)))
  have hpos : ‖∫ β in δ..(1 / 2 : ℝ), f β‖ ≤ (1 / 2) * (1 / δ) := by
    refine hb f hf fun x hx => he ?_ ?_
    · simpa [abs_of_pos (hδ.trans_le hx.1)] using hδ.trans_le hx.1
    · simpa [abs_of_pos (hδ.trans_le hx.1)] using hx.2
  have hneg : ‖∫ β in (-1 / 2 : ℝ)..(-δ), f β‖ ≤ (1 / 2) * (1 / δ) := by
    rw [neg_div, ← intervalIntegral.integral_comp_neg (f := f) (a := δ) (b := (1 / 2 : ℝ))]
    refine hb (fun x => f (-x)) (hf.comp continuous_neg) fun x hx => ?_
    have hxpos := hδ.trans_le hx.1
    simpa [abs_of_pos hxpos] using
      (he (x := -x) (by simpa [abs_of_pos hxpos] using hxpos)
        (by simpa [abs_of_pos hxpos] using hx.2))
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) (-δ)) (hf.intervalIntegrable (-δ) δ)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1 / 2) δ) (hf.intervalIntegrable δ (1 / 2))
  change ‖(∫ β in (-δ)..δ, f β) - (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f β)‖ ≤ _
  rw [← hsplit₂, ← hsplit₁, show
    (∫ β in (-δ)..δ, f β) -
      ((∫ β in (-1 / 2 : ℝ)..(-δ), f β) + (∫ β in (-δ)..δ, f β) +
        (∫ β in δ..(1 / 2 : ℝ), f β)) =
      -((∫ β in (-1 / 2 : ℝ)..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β)) by ring,
    norm_neg]
  exact (norm_add_le _ _).trans (by linarith only [hneg, hpos])

private theorem reduced_sum (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℂ) (hf : f 0 = f q) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), f a) =
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), f a := by
  by_cases h : q = 1
  · subst q
    simpa using hf
  · apply Finset.sum_congr _ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hal, hac⟩
      have ha : a ≠ 0 := by
        intro he
        apply h
        simpa [he] using hac
      exact ⟨⟨by omega, by omega⟩, hac⟩
    · rintro ⟨⟨_, hal⟩, hac⟩
      have ha : a ≠ q := by
        intro he
        apply h
        simpa [he] using hac
      exact ⟨by omega, hac⟩

private theorem phase_periodic (k : ℕ) : Function.Periodic (fun θ => ee (-(k : ℝ) * θ)) 1 := by
  intro θ
  change ee (-(k : ℝ) * (θ + 1)) = ee (-(k : ℝ) * θ)
  rw [show -(k : ℝ) * (θ + 1) = -(k : ℝ) * θ + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
    ee_add_int]

private theorem majorCoeff_eq_sum {N Q k : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ)) :
    majorCoeff N Q k =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
        ∫ β in (-((Q : ℝ) / N))..((Q : ℝ) / N),
          primeSum N ((a : ℝ) / q + β) ^ 2 * ee (-(k : ℝ) * ((a : ℝ) / q + β)) := by
  let f : ℝ → ℂ := fun θ => primeSum N θ ^ 2 * ee (-(k : ℝ) * θ)
  have hf : Continuous f := (cont_sharp _).pow 2 |>.mul (continuous_ee_mul _)
  have hfp : Function.Periodic f 1 := by
    intro θ
    dsimp only [f]
    have hp := phase_periodic k θ
    change ee (-(k : ℝ) * (θ + 1)) = ee (-(k : ℝ) * θ) at hp
    rw [prime_per N θ, hp]
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hs := KcOmegaVeryShortAsymptotic.MajorArcs.majorArcs_integral_eq_sum
    hf hfp hN hQ' hQ' hdis
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
  change (∫ θ in Set.Ioc (0 : ℝ) 1, (majorArcs N Q Q).indicator f θ) = _ at hs
  rw [setIntegral_indicator (measurableSet_majorArcs _ _ _),
    setIntegral_congr_set (ae_eq_set_inter Ioc_ae_eq_Icc .rfl), Nat.floor_natCast] at hs
  rw [majorCoeff, hs]
  refine Finset.sum_congr rfl fun q hq => ?_
  apply reduced_sum q (Finset.mem_Icc.mp hq).1
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from (Finset.mem_Icc.mp hq).1)
  apply intervalIntegral.integral_congr
  intro β _
  change f ((↑(0 : ℕ) : ℝ) / q + β) = f ((q : ℝ) / q + β)
  rw [Nat.cast_zero, zero_div, zero_add, div_self hqpos.ne', add_comm 1]
  exact (hfp β).symm


set_option maxHeartbeats 850000 in
private theorem major_estimate {N Q k : ℕ} {M : ℂ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ)) {D : ℝ} (_hD : 0 ≤ D)
    (happrox : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ∀ β ∈ Set.Icc (-((Q : ℝ) / N)) ((Q : ℝ) / N),
        ‖primeSum N ((a : ℝ) / q + β) ^ 2 - (coefficient q * vSum N β) ^ 2‖ ≤ D)
    (hfull : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum N β ^ 2 * ee (-(k : ℝ) * β)) =
      M) :
    let δ := (Q : ℝ) / N
    ‖majorCoeff N Q k - M * ramSeries Q k‖ ≤
      2 * δ * (Q : ℝ) ^ 2 * D + (1 / δ) * ‖ramSeries Q k‖ := by
  intro δ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hQreal : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hδ : 0 < δ := div_pos hQpos hNpos
  have hsmall : 2 * (Q : ℝ) ^ 2 * δ < 1 := by
    dsimp [δ]
    rw [show 2 * (Q : ℝ) ^ 2 * ((Q : ℝ) / N) = (2 * (Q : ℝ) ^ 2 * Q) / N by ring]
    exact (div_lt_one hNpos).2 hdis
  have hδhalf : δ ≤ 1 / 2 := by
    have hpow : 1 ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQreal
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hδ.le]
  let V : ℝ → ℂ := fun β => vSum N β ^ 2 * ee (-(k : ℝ) * β)
  let J : ℂ := ∫ β in (-δ)..δ, V β
  let main : ℕ → ℕ → ℂ := fun q a => coefficient q ^ 2 *
    ee (-(k : ℝ) * ((a : ℝ) / (q : ℝ)))
  let arc : ℕ → ℕ → ℂ := fun q a =>
    ∫ β in (-δ)..δ, primeSum N ((a : ℝ) / q + β) ^ 2 *
      ee (-(k : ℝ) * ((a : ℝ) / q + β))
  have heach : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ‖arc q a - J * main q a‖ ≤ (2 * δ) * D := by
    intro q hq a ha
    let f : ℝ → ℂ := fun β => primeSum N ((a : ℝ) / q + β) ^ 2 *
      ee (-(k : ℝ) * ((a : ℝ) / q + β))
    have hf : Continuous f :=
      (((cont_sharp _).comp (continuous_const.add continuous_id)).pow 2).mul
        ((continuous_ee_mul _).comp (continuous_const.add continuous_id))
    have hV : Continuous V := (continuous_vSum _).pow 2 |>.mul (continuous_ee_mul _)
    have hmodel :
        (fun β => (coefficient q * vSum N β) ^ 2 *
            ee (-(k : ℝ) * ((a : ℝ) / q + β))) = fun β => main q a * V β := by
      funext β
      rw [mul_add, ee_add]
      dsimp [main, V]
      ring
    have herr : ∀ β, f β - main q a * V β =
        (primeSum N ((a : ℝ) / q + β) ^ 2 - (coefficient q * vSum N β) ^ 2) *
          ee (-(k : ℝ) * ((a : ℝ) / q + β)) := by
      intro β
      rw [sub_mul]
      change f β - main q a * V β = f β - _
      rw [congrFun hmodel β]
    have hb : ‖∫ β in (-δ)..δ, f β - main q a * V β‖ ≤ D * |δ - (-δ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hβ
      rw [herr, norm_mul, norm_ee, mul_one]
      exact happrox q hq a ha β ⟨hβ.1.le, hβ.2⟩
    have hmodel_cont : Continuous (fun β => main q a * V β) := continuous_const.mul hV
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (hmodel_cont.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hb
    rw [mul_comm J]
    exact hb.trans_eq (by rw [abs_of_nonneg (by linarith)]; ring)
  have hsums : ‖majorCoeff N Q k - J * ramSeries Q k‖ ≤ 2 * δ * (Q : ℝ) ^ 2 * D := by
    have hd : ‖majorCoeff N Q k - J * ramSeries Q k‖ =
        ‖∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
          (arc q a - J * main q a)‖ := by
      rw [majorCoeff_eq_sum hN hQ hdis, ramSeries, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [main]
      ring
    rw [hd]
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ‖∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
          (arc q a - J * main q a)‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Icc 1 Q, (Q : ℝ) * (2 * δ * D) := by
        refine Finset.sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _ ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), (2 * δ) * D :=
            Finset.sum_le_sum fun a ha => heach q hq a ha
          _ ≤ (Q : ℝ) * (2 * δ * D) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast ((Finset.card_filter_le _ _).trans
              (by simpa [Nat.card_Icc] using (Finset.mem_Icc.mp hq).2) :
              ((Finset.Icc 1 q).filter (fun a => a.Coprime q)).card ≤ Q)
      _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring
  have htail := vSum_tail N k hδ hδhalf
  rw [hfull] at htail
  have htail' : ‖J - M‖ ≤ 1 / δ := htail
  calc
    _ = ‖(majorCoeff N Q k - J * ramSeries Q k) +
          (J - M) * ramSeries Q k‖ := by congr 1; ring
    _ ≤ ‖majorCoeff N Q k - J * ramSeries Q k‖ +
          ‖J - M‖ * ‖ramSeries Q k‖ := by
      rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ _ := add_le_add hsums (mul_le_mul_of_nonneg_right htail' (norm_nonneg _))

private theorem pp_log_budget (r s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ^ r ≤ c * (n:ℝ)^s := by
  apply (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (p := fun x : ℝ => Real.log x ^ r ≤ c * x^s)
  filter_upwards [(isLittleO_log_rpow_rpow_atTop r hs).bound hc, eventually_ge_atTop (1:ℝ)] with x h hx
  have hL := Real.log_nonneg hx
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using h


private theorem finite_patch (f : ℕ → ℕ → ℝ) (N : ℕ) :
    ∃ c : ℝ, ∀ x h : ℕ, x ≤ N → h ≤ N → f x h ≤ c := by
  let g : Fin (N+1) × Fin (N+1) → ℝ := fun p => f p.1.val p.2.val
  obtain ⟨c, hc⟩ := (Set.finite_range g).bddAbove
  refine ⟨c, ?_⟩
  intro x h hx hh
  exact hc ⟨(⟨x, by omega⟩, ⟨h, by omega⟩), rfl⟩

private theorem log_ge_one {X : ℕ} (hX : 4 ≤ X) : 1 ≤ Real.log (X : ℝ) := by
  have hX' : (4 : ℝ) ≤ X := by exact_mod_cast hX
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]


private theorem mangoldt_pointwise_bridge (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
    let e := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I)
    ‖∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ ≤
      2 * Real.sqrt n * Real.log n := by
  intro w e
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul,e,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,w,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)


private theorem log_le_dyadic {n : ℕ} (hn : 8 ≤ n) :
    Real.log n ≤ (Nat.log 2 (n + 2) : ℝ) := by
  let k := Nat.log 2 (n+2)
  have hk : 3 ≤ k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow : n < 2 ^ (k+1) := by have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2); dsimp [k]; omega
  have hl := Real.log_le_log hnpos (by exact_mod_cast hpow.le : (n:ℝ) ≤ 2^(k+1))
  rw [Real.log_pow] at hl
  push_cast at hl
  have hlog : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  change _ ≤ (k:ℝ)
  calc _ ≤ ((k:ℝ)+1)*Real.log 2 := hl
       _ ≤ (k+1)*(3/4:ℝ) := by gcongr
       _ ≤ k := by linarith


private theorem ramSeries_eq (Q k : ℕ) :
    ramSeries Q k = PerelliPintzArithmetic.ramSeries Q k := by
  simp only [ramSeries, coefficient,
    PerelliPintzArithmetic.ramSeries, PerelliPintzArithmetic.coefficient,
    RamanujanDivisorExpansion.E_eq, ee]


open Finset

open PerelliPintzArithmetic (singular)

private theorem log_comparison_window (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ) (X H : ℕ), 8 * A ≤ B → 4 ≤ X →
      H ≤ X → (X : ℝ) ^ (1 / 3 : ℝ) ≤ H →
      let P := max 3 (Nat.floor ((Real.log (X : ℝ)) ^ B))
      let Q := Nat.floor ((Real.log (X : ℝ)) ^ B)
      (∑ k ∈ (Ioc X (X + H)).filter (fun k => 2 ∣ k),
        ‖PerelliPintzArithmetic.ramSeries Q k - (singular P k : ℂ)‖ ^ 2) ≤ C * H * (Real.log (X : ℝ)) ^ (-A) := by
  obtain ⟨C, hC, hbound⟩ := PerelliPintzArithmetic.comparison_window
  refine ⟨2 * C, by positivity, ?_⟩
  intro B X H hB hX hHX hroot P Q
  let l := Real.log (X : ℝ)
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hl1 : 1 ≤ l := by
    dsimp [l]
    have he : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) he
  have hl : 0 < l := by linarith
  have hb : l ^ (8 * A) ≤ l ^ B := Real.rpow_le_rpow_of_exponent_le hl1 hB
  have hlpow : 1 ≤ l ^ (8 * A) := Real.one_le_rpow hl1 (by positivity)
  have hfloor (x : ℝ) (hx₁ : l ^ (8 * A) ≤ x) :
      l ^ (8 * A) / 2 ≤ (Nat.floor x : ℝ) :=
    (div_le_div_of_nonneg_right hx₁ (by norm_num)).trans (Nat.div_two_lt_floor (hlpow.trans hx₁)).le
  have hP : l ^ (8 * A) / 2 ≤ (P : ℝ) :=
    (hfloor _ hb).trans (by exact_mod_cast le_max_right 3 (Nat.floor (l ^ B)))
  have hQ : l ^ (8 * A) / 2 ≤ (Q : ℝ) := hfloor _ hb
  have hQ₁ : 1 ≤ Q := (Nat.one_le_floor_iff _).mpr (hlpow.trans hb)
  have hmin : l ^ (8 * A) / 2 ≤ ((min P Q : ℕ) : ℝ) := by
    simpa only [Nat.cast_min] using le_min hP hQ
  have hpow : ((min P Q : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) ≤ 2 * l ^ (-A) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by norm_num)).trans ?_
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hl.le,
      show (8 * A) * (-(1 / 8) : ℝ) = -A by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
    have h2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm ..)
  calc
    _ ≤ C * H * ((min P Q : ℕ) : ℝ) ^ (-(1 / 8) : ℝ) :=
      hbound X H P Q (by omega) hHX hroot (le_max_left ..) hQ₁
    _ ≤ C * H * (2 * l ^ (-A)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring
private theorem phase_eq (x : ℝ) : GoldbachMajorArc.phase x = ee x :=
  RamanujanDivisorExpansion.E_eq x

private theorem unitMean_eq {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) :
    GoldbachMajorArc.unitMean q a = coefficient q := by
  rw [GoldbachMajorArc.unitMean_eq_ram ha, coefficient]
  congr 1
  rcases eq_or_lt_of_le hq with rfl | hq'
  · simp [GoldbachMajorArc.ram_one]
  have hq2 : 2 ≤ q := by omega
  have hram : GoldbachMajorArc.ram q 1 = RamanujanDivisorExpansion.cR q 1 := by
    unfold GoldbachMajorArc.ram RamanujanDivisorExpansion.cR
    rw [RamanujanDivisorExpansion.filter_coprime_Icc_eq_range q hq2]
    simp [GoldbachMajorArc.phase, RamanujanDivisorExpansion.E]
  rw [hram, RamanujanDivisorExpansion.cR_eq_sum_divisors q 1 hq2,
    Finset.sum_eq_single_of_mem q (by simp [Nat.mem_divisors, show q ≠ 0 by omega])]
  · rw [show q.div q = 1 from Nat.div_self (by omega)]
    simp
  · intro d hd hdq
    have hdiv := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdiv (by omega)
    have hn : q.div d ≠ 1 := by
      intro hd1
      have hcancel : q.div d * d = q := Nat.div_mul_cancel hdiv
      rw [hd1, one_mul] at hcancel
      exact hdq hcancel
    simp [hn]

private theorem kernel_eq (N : ℕ) (β : ℝ) :
    GoldbachMajorArc.kernel N β = 1 + vSum N β := by
  unfold GoldbachMajorArc.kernel vSum
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
  simp only [Nat.cast_zero, zero_mul, phase_eq, ee_zero]
  congr 1

private theorem prime_weight_bridge (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    ‖primeSum N θ - GoldbachMajorArc.primeSum N θ‖ ≤
      2 * Real.sqrt N * Real.log N := by
  have hb := mangoldt_pointwise_bridge N hN θ
  dsimp only at hb
  have hset : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hs : primeSum N θ = ∑ n ∈ Finset.range (N + 1),
      (ArithmeticFunction.vonMangoldt n : ℂ) * GoldbachMajorArc.phase ((n : ℝ) * θ) := by
    unfold primeSum
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
    simp [hset, phase_eq]
  rw [hs, GoldbachMajorArc.primeSum, ← Finset.sum_sub_distrib]
  convert hb using 2
  apply Finset.sum_congr rfl
  intro n _
  unfold GoldbachMajorArc.primeWeight GoldbachMajorArc.phase
  push_cast
  ring

set_option maxHeartbeats 900000 in
private theorem unconditional_approx (b : ℕ) (hb : 0 < b) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (q a : ℕ), 1 ≤ q →
      q ≤ Nat.floor (Real.log (N : ℝ) ^ b) →
      Nat.Coprime a q → ∀ β : ℝ,
      |β| ≤ (Nat.floor (Real.log (N : ℝ) ^ b) : ℝ) / (N : ℝ) →
      ‖primeSum N ((a : ℝ) / (q : ℝ) + β) - coefficient q * vSum N β‖ ≤
        (N : ℝ) * Real.log (N : ℝ) ^ (-D) := by
  let K : ℕ := ⌈D⌉₊ + 2 * b
  obtain ⟨M, hM, hpref⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error b K hb
  have hsave := (tendsto_order.mp (GoldbachMajorArc.Polylog.envelope_saving b K M)).2
    (1 / 100 : ℝ) (by norm_num)
  filter_upwards [eventually_ge_atTop (8 : ℕ), hpref, hsave,
    pp_log_budget (D + 1) (1 / 2) (1 / 8) (by norm_num) (by norm_num)]
    with N hN hp hs hpow q a hq hqQ ha β hβ
  let Q := Nat.floor (Real.log (N : ℝ) ^ b)
  let L := Real.log (N : ℝ)
  let E := GoldbachMajorArc.Polylog.errorEnvelope b K M N
  have hL : 1 ≤ L := log_ge_one (by omega)
  have hL0 : 0 < L := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hq.trans hqQ
  have hQh : (Q : ℝ) ≤ L ^ b := Nat.floor_le (by positivity)
  have hcut : q ≤ GoldbachMajorArc.Polylog.cutoff b N := by
    exact_mod_cast (show (q : ℝ) ≤ ((GoldbachMajorArc.Polylog.cutoff b N : ℕ) : ℝ) from
      (Nat.cast_le.mpr hqQ).trans (hQh.trans (by
        unfold GoldbachMajorArc.Polylog.cutoff
        push_cast
        exact pow_le_pow_left₀ hL0.le (log_le_dyadic hN) _)))
  have hr := GoldbachMajorArc.Polylog.rational_arc_error (Q := Q * q) (a := a)
    (show 0 < N by omega) (show 0 < q by omega)
    (β := β) (by
      rwa [Nat.cast_mul, mul_comm (q : ℝ) (N : ℝ), mul_div_mul_right _ _ hq0.ne'])
  have hE : 0 ≤ E := by unfold E GoldbachMajorArc.Polylog.errorEnvelope; positivity
  have hfac : 1 + 2 * Real.pi * (((Q * q : ℕ) : ℝ) / q) ≤ 9 * (Q : ℝ) := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ hq0.ne']
    nlinarith only [hQ1, mul_le_mul_of_nonneg_right Real.pi_lt_d2.le
      (show (0 : ℝ) ≤ Q by positivity)]
  have hprime : ‖GoldbachMajorArc.primeSum N ((a : ℝ) / q + β) -
      coefficient q * GoldbachMajorArc.kernel N β‖ ≤ (N : ℝ) * L ^ (-D) / 2 := by
    rw [← unitMean_eq hq ha]
    refine hr.trans ((mul_le_mul (hp q a (by omega) hcut) hfac (by positivity) (by positivity)).trans ?_)
    change (q : ℝ) * E * (9 * (Q : ℝ)) ≤ _
    have hqL : (q : ℝ) ≤ L ^ b := (Nat.cast_le.mpr hqQ).trans hQh
    have hK : D + 2 * (b : ℝ) ≤ (K : ℝ) := by
      dsimp [K]
      push_cast
      linarith [Nat.le_ceil D]
    have hscaled : L ^ (D + 2 * (b : ℝ)) * E ≤ (N : ℝ) / 100 := by
      change L ^ K * E / (N : ℝ) < 1 / 100 at hs
      have h := (div_lt_iff₀ hN0).mp hs
      rw [← Real.rpow_natCast] at h
      linarith only [h, mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL hK) hE]
    have hLid : (L ^ b) ^ 2 = L ^ (2 * (b : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      push_cast
      congr 1
      ring
    have hid : (L ^ b) ^ 2 * E = (L ^ (D + 2 * (b : ℝ)) * E) * L ^ (-D) := by
      rw [hLid, show L ^ (D + 2 * (b : ℝ)) * E * L ^ (-D) =
        (L ^ (D + 2 * (b : ℝ)) * L ^ (-D)) * E by ring, ← Real.rpow_add hL0,
        show D + 2 * (b : ℝ) + -D = 2 * (b : ℝ) by ring]
    calc
      _ ≤ 9 * ((L ^ b) ^ 2 * E) := by
        have hh := mul_le_mul hqL hQh (by positivity) (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_right hh hE]
      _ ≤ _ := by
        rw [hid]
        nlinarith only [mul_le_mul_of_nonneg_right hscaled (Real.rpow_nonneg hL0.le (-D)),
          show 0 ≤ (N : ℝ) * L ^ (-D) by positivity]
  have hsqrt : 1 ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hres : 2 * Real.sqrt N * L + 1 ≤ (N : ℝ) * L ^ (-D) / 2 := by
    change L ^ (D + 1) ≤ 1 / 8 * (N : ℝ) ^ (1 / 2 : ℝ) at hpow
    rw [← Real.sqrt_eq_rpow, Real.rpow_add_one hL0.ne'] at hpow
    have he := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ Real.sqrt N * L ^ (-D) by positivity)
    have hcancel : L ^ D * L ^ (-D) = 1 := by
      rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have hleft : L ^ D * L * (Real.sqrt N * L ^ (-D)) = Real.sqrt N * L := by
      rw [show L ^ D * L * (Real.sqrt N * L ^ (-D)) =
        (L ^ D * L ^ (-D)) * (Real.sqrt N * L) by ring, hcancel, one_mul]
    have hright : (1 / 8 : ℝ) * Real.sqrt N * (Real.sqrt N * L ^ (-D)) =
        1 / 8 * (N : ℝ) * L ^ (-D) := by
      rw [show (1 / 8 : ℝ) * Real.sqrt N * (Real.sqrt N * L ^ (-D)) =
        1 / 8 * (Real.sqrt N * Real.sqrt N) * L ^ (-D) by ring,
        Real.mul_self_sqrt hN0.le]
    rw [hleft, hright] at he
    linarith only [he, mul_le_mul hL hsqrt (by norm_num) hL0.le,
      show 0 ≤ (N : ℝ) * L ^ (-D) by positivity]
  let θ := (a : ℝ) / q + β
  have hdec : primeSum N θ - coefficient q * vSum N β =
      (primeSum N θ - GoldbachMajorArc.primeSum N θ) +
        (GoldbachMajorArc.primeSum N θ - coefficient q * GoldbachMajorArc.kernel N β) +
        coefficient q := by rw [kernel_eq]; ring
  change ‖primeSum N θ - coefficient q * vSum N β‖ ≤ (N : ℝ) * L ^ (-D)
  rw [hdec]
  exact (norm_add_le _ _).trans (by
    linarith only [norm_add_le (primeSum N θ - GoldbachMajorArc.primeSum N θ)
      (GoldbachMajorArc.primeSum N θ - coefficient q * GoldbachMajorArc.kernel N β),
      prime_weight_bridge N (by omega) θ, hprime, norm_coefficient_le_one q hq, hres])

private theorem vSum_sq_integral_eq_truncated {N k : ℕ} (hk : N < k) (hk' : k ≤ 2 * N) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum N β ^ 2 * ee (-(k : ℝ) * β)) =
      (2 * (N : ℂ) - (k : ℂ) + 1) := by
  let f (m n : ℕ) (x : ℝ) := ee ((((m : ℤ) + n - k : ℤ) : ℝ) * x)
  have hcont (m n : ℕ) : Continuous (f m n) := continuous_ee_mul _
  have hexpand (x : ℝ) : vSum N x ^ 2 * ee (-(k : ℝ) * x) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, f m n x := by
    unfold vSum
    simp only [pow_two, sum_mul, mul_sum]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro n _
    rw [← ee_add, ← ee_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral_finset_sum_helper]
  · have hinner (m : ℕ) :
        (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ n ∈ Icc 1 N, f m n x) =
          ∑ n ∈ Icc 1 N, if m + n = k then (1 : ℂ) else 0 := by
      rw [intervalIntegral_finset_sum_helper]
      · apply sum_congr rfl
        intro n _
        unfold f
        simp only [integral_ee_int_symm, show ((m : ℤ) + n - k = 0) ↔ m + n = k by omega]
      · exact fun n _ => (hcont m n).intervalIntegrable _ _
    simp_rw [hinner]
    have hs (m : ℕ) (hm : m ∈ Icc 1 N) :
        (∑ n ∈ Icc 1 N, if m + n = k then (1 : ℂ) else 0) =
          if k - N ≤ m then 1 else 0 := by
      have hm' := mem_Icc.mp hm
      split_ifs with hlo
      · have hmem : k - m ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
        rw [sum_eq_single_of_mem (k - m) hmem]
        · simp [show m + (k - m) = k by omega]
        · intro n _ hn
          simp [show m + n ≠ k by omega]
      · exact sum_eq_zero fun n hn => by
          have hn' := (mem_Icc.mp hn).2
          simp [show m + n ≠ k by omega]
    calc
      _ = ∑ m ∈ Icc 1 N, if k - N ≤ m then (1 : ℂ) else 0 := sum_congr rfl hs
      _ = ((N + 1 - (k - N) : ℕ) : ℂ) := by
        rw [← sum_filter, show (Icc 1 N).filter (fun m => k - N ≤ m) = Icc (k - N) N by
          ext m
          simp only [mem_filter, mem_Icc]
          omega]
        simp [Nat.card_Icc]
      _ = _ := by
        rw [Nat.cast_sub (show k - N ≤ N + 1 by omega), Nat.cast_sub hk.le, Nat.cast_add, Nat.cast_one]
        ring
  · exact fun m _ => (continuous_sum_helper _ _ fun n _ => hcont m n).intervalIntegrable _ _

set_option maxHeartbeats 900000 in
private theorem major_analytic (A : ℝ) (b : ℕ) (hA : 0 < A) (hb : 0 < b)
    (hBA : A ≤ 2 * (b : ℝ)) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ N →
      let Q := Nat.floor (Real.log (N : ℝ) ^ b)
      let u := 4 * (N : ℝ) * Real.log (N : ℝ) ^ (-A)
      let v := (N : ℝ) / (Q : ℝ)
      u ^ 2 ≤ 16 * (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (-A) ∧
        (v + 1) ^ 2 ≤ 16 * (N : ℝ) ^ 2 * Real.log (N : ℝ) ^ (-A) ∧
        ∀ k : ℕ, N < k → k ≤ 2 * N →
          ‖majorCoeff N Q k - (2 * (N : ℂ) - (k : ℂ) + 1) * ramSeries Q k‖ ≤
            u + v * ‖ramSeries Q k‖ := by
  let B₀ : ℝ := b
  let d := 3 * B₀ + A + 1
  have happrox := unconditional_approx b hb d
  have hB : 0 < B₀ := by
    change 0 < (b : ℝ)
    exact_mod_cast hb
  have hsize := pp_log_budget (3 * B₀) 1 (1 / 4) (by norm_num) (by norm_num)
  filter_upwards [happrox, hsize] with N happrox hsize
  intro hN4 Q u v
  let l := Real.log (N : ℝ)
  have hQeq : Q = Nat.floor (l ^ B₀) := by dsimp [Q, l, B₀]; rw [Real.rpow_natCast]
  have hN₀ : 0 < N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hl : 1 ≤ l := log_ge_one hN4
  have hlpos : 0 < l := by linarith
  have hrp : 1 ≤ l ^ B₀ := Real.one_le_rpow hl hB.le
  have hQ₀ : 1 ≤ Q := by rw [hQeq]; exact Nat.le_floor hrp
  have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast hQ₀
  have hQpos : (0 : ℝ) < Q := by linarith
  have hfloor_lo : l ^ B₀ / 2 ≤ (Q : ℝ) := by rw [hQeq]; exact (Nat.div_two_lt_floor hrp).le
  have hfloor_hi : (Q : ℝ) ≤ l ^ B₀ := by rw [hQeq]; exact Nat.floor_le (by positivity)
  have hqpow : (Q : ℝ) ^ 2 * (Q : ℝ) ≤ l ^ (3 * B₀) := by
    refine (mul_le_mul (pow_le_pow_left₀ hQpos.le hfloor_hi 2) hfloor_hi
      hQpos.le (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_natCast (l ^ B₀) 2, ← Real.rpow_mul hlpos.le, ← Real.rpow_add hlpos]
    congr 1
    push_cast
    ring
  have hdis : 2 * (Q : ℝ) ^ 2 * (Q : ℝ) < (N : ℝ) := by
    rw [Real.rpow_one] at hsize
    linarith only [hsize, hqpow, hN]
  have hQle : (Q : ℝ) ≤ N := by
    have hqq : 1 ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ
    have hmul := mul_le_mul_of_nonneg_right hqq hQpos.le
    nlinarith only [hdis, hmul, hQpos]
  have hpowA : l ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (by linarith)
  have huA : u ^ 2 ≤ 16 * (N : ℝ) ^ 2 * l ^ (-A) := by
    have hs := mul_le_mul_of_nonneg_left hpowA (Real.rpow_nonneg hlpos.le (-A))
    have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 16 * (N : ℝ) ^ 2 by positivity)
    change (4 * (N : ℝ) * l ^ (-A)) ^ 2 ≤ _
    nlinarith only [hs']
  have hv₀ : 1 ≤ v := (one_le_div hQpos).2 hQle
  have hvB : v + 1 ≤ 4 * (N : ℝ) * l ^ (-B₀) := by
    have hlb : 0 < l ^ B₀ := Real.rpow_pos_of_pos hlpos _
    calc
      _ ≤ 2 * v := by linarith
      _ ≤ 2 * ((N : ℝ) / (l ^ B₀ / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hN.le
          (by positivity) hfloor_lo) (by norm_num)
      _ = 4 * (N : ℝ) * l ^ (-B₀) := by
        rw [Real.rpow_neg hlpos.le]
        field_simp
        ring
  have hvA : (v + 1) ^ 2 ≤ 16 * (N : ℝ) ^ 2 * l ^ (-A) := by
    refine (pow_le_pow_left₀ (by linarith) hvB 2).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (l ^ (-B₀)) 2, ← Real.rpow_mul hlpos.le]
    rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith : -B₀ * 2 ≤ -A)) (by positivity)
  refine ⟨huA, hvA, ?_⟩
  intro k hk hk'
  let err := 2 * (N : ℝ) ^ 2 * l ^ (1 - d)
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hlocal : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ∀ β ∈ Set.Icc (-((Q : ℝ) / N)) ((Q : ℝ) / N),
        ‖primeSum N ((a : ℝ) / q + β) ^ 2 -
          (coefficient q * vSum N β) ^ 2‖ ≤
            err := by
    intro q hq a ha β hβ
    have hq' := Finset.mem_Icc.mp hq
    have hcop := (Finset.mem_filter.mp ha).2
    let z := primeSum N ((a : ℝ) / q + β)
    let w := coefficient q * vSum N β
    have hz : ‖z‖ ≤ (N : ℝ) * l := norm_primeSum_le _ _
    have hw : ‖w‖ ≤ (N : ℝ) := by
      dsimp [w]
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul
        (norm_coefficient_le_one q hq'.1)
        (norm_vSum_le N β) (norm_nonneg _) (by norm_num)
    have hzw : ‖z - w‖ ≤ (N : ℝ) * l ^ (-d) :=
      happrox q a hq'.1 hq'.2 hcop β (abs_le.mpr hβ)
    have hsum : ‖z + w‖ ≤ 2 * (N : ℝ) * l := by
      have h := mul_le_mul_of_nonneg_left hl hN.le
      exact (norm_add_le z w).trans (by linarith only [hz, hw, h])
    change ‖z ^ 2 - w ^ 2‖ ≤ err
    rw [show z ^ 2 - w ^ 2 = (z - w) * (z + w) by ring, norm_mul]
    calc
      _ ≤ ((N : ℝ) * l ^ (-d)) * (2 * (N : ℝ) * l) :=
        mul_le_mul hzw hsum (norm_nonneg _) (by positivity)
      _ = err := by
        dsimp only [err]
        rw [show 1 - d = -d + 1 by ring, Real.rpow_add hlpos, Real.rpow_one]
        ring
  have hmain := major_estimate (show 1 ≤ N by omega) hQ₀ hdis
    herr hlocal (vSum_sq_integral_eq_truncated hk hk')
  have hreplace : 2 * ((Q : ℝ) / N) * (Q : ℝ) ^ 2 * err ≤ u := by
    calc
      _ = 4 * (N : ℝ) * ((Q : ℝ) ^ 2 * (Q : ℝ)) * l ^ (1 - d) := by
        dsimp only [err]
        field_simp
        ring
      _ ≤ 4 * (N : ℝ) * l ^ (3 * B₀) * l ^ (1 - d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqpow (by positivity))
          (Real.rpow_nonneg hlpos.le _)
      _ = 4 * (N : ℝ) * l ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hlpos]
        congr 1
        dsimp [d]
        ring
  have hv_eq : 1 / ((Q : ℝ) / N) = v := by simp [v]
  exact hmain.trans (add_le_add hreplace (by rw [hv_eq]))

private def window (X H : ℕ) : Finset ℕ :=
  (Ioc X (X + H)).filter (fun k => 2 ∣ k)

private def weight (A : ℝ) (X H : ℕ) : ℝ :=
  (H : ℝ) * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)

private def length (X k : ℕ) : ℂ := 2 * (X : ℂ) - (k : ℂ) + 1

set_option maxHeartbeats 650000 in
private theorem major_window_of_bounds (A : ℝ) (X H Q : ℕ) (hH : H ≤ X)
    (σ : ℕ → ℝ) (r : ℕ → ℂ) (u v c₁ c₂ : ℝ)
    (huA : u ^ 2 ≤ 16 * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A))
    (hvA : (v + 1) ^ 2 ≤ 16 * (X : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A))
    (hpoint : ∀ k ∈ window X H,
      ‖majorCoeff X Q k - length X k * r k‖ ≤ u + v * ‖r k‖)
    (hr : (∑ k ∈ Finset.Ioc X (X + H), ‖r k‖ ^ 2) ≤ c₁ * (H : ℝ))
    (hσ : (∑ k ∈ window X H, ‖r k - (σ k : ℂ)‖ ^ 2) ≤
      c₂ * (H : ℝ) * Real.log (X : ℝ) ^ (-A)) :
    (∑ k ∈ window X H, ‖majorCoeff X Q k - length X k * (σ k : ℂ)‖ ^ 2) ≤
      (48 + 48 * c₁ + 3 * c₂) * weight A X H := by
  let N : ℕ := X
  have hcard : (window X H).card ≤ H := by
    unfold window
    exact (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ioc])
  have hr' : (∑ k ∈ window X H, ‖r k‖ ^ 2) ≤ c₁ * (H : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => sq_nonneg ‖r k‖)).trans hr
  have hterm (k : ℕ) (hk : k ∈ window X H) :
      ‖majorCoeff N Q k - length X k * (σ k : ℂ)‖ ^ 2 ≤
        3 * (u ^ 2 + (v + 1) ^ 2 * ‖r k‖ ^ 2 + (N : ℝ) ^ 2 * ‖r k - (σ k : ℂ)‖ ^ 2) := by
    have hkI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
    have hkN : k ≤ 2 * X := by omega
    have hlen : ‖length X k‖ ≤ (X : ℝ) := by
      have hlo : (X : ℝ) + 1 ≤ k := by exact_mod_cast (show X + 1 ≤ k by omega)
      have hhi : (k : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hkN
      rw [show length X k = ((2 * (X : ℝ) - (k : ℝ) + 1 : ℝ) : ℂ) by
        simp [length], Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have hdecomp : majorCoeff N Q k - length X k * (σ k : ℂ) =
        (majorCoeff N Q k - length X k * r k) + length X k * (r k - (σ k : ℂ)) := by ring
    have hbound :
        ‖majorCoeff N Q k - length X k * (σ k : ℂ)‖ ≤
          u + (v + 1) * ‖r k‖ + (N : ℝ) * ‖r k - (σ k : ℂ)‖ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hh := mul_le_mul_of_nonneg_right hlen (norm_nonneg (r k - (σ k : ℂ)))
      change _ ≤ u + (v + 1) * ‖r k‖ + (X : ℝ) * ‖r k - (σ k : ℂ)‖
      linarith only [hpoint k hk, hh, norm_nonneg (r k)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
    nlinarith only [sq_nonneg (u - (v + 1) * ‖r k‖),
      sq_nonneg (u - (N : ℝ) * ‖r k - (σ k : ℂ)‖),
      sq_nonneg ((v + 1) * ‖r k‖ - (N : ℝ) * ‖r k - (σ k : ℂ)‖)]
  have hU : ((window X H).card : ℝ) * u ^ 2 ≤
      (H : ℝ) * (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) :=
    mul_le_mul (by exact_mod_cast hcard) huA (sq_nonneg _) (by positivity)
  have hV : (v + 1) ^ 2 * (∑ k ∈ window X H, ‖r k‖ ^ 2) ≤
      (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) * (c₁ * (H : ℝ)) := by
    exact mul_le_mul hvA hr' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hS := mul_le_mul_of_nonneg_left hσ (sq_nonneg (N : ℝ))
  calc
    _ ≤ ∑ k ∈ window X H,
        3 * (u ^ 2 + (v + 1) ^ 2 * ‖r k‖ ^ 2 + (N : ℝ) ^ 2 * ‖r k - (σ k : ℂ)‖ ^ 2) :=
      Finset.sum_le_sum hterm
    _ = 3 * (((window X H).card : ℝ) * u ^ 2 +
        (v + 1) ^ 2 * (∑ k ∈ window X H, ‖r k‖ ^ 2) +
        (N : ℝ) ^ 2 * (∑ k ∈ window X H, ‖r k - (σ k : ℂ)‖ ^ 2)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 3 * ((H : ℝ) * (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) +
        (16 * (N : ℝ) ^ 2 * Real.log (X : ℝ) ^ (-A)) * (c₁ * (H : ℝ)) +
        (N : ℝ) ^ 2 * (c₂ * (H : ℝ) * Real.log (X : ℝ) ^ (-A))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hU hV) hS) (by norm_num)
    _ = _ := by unfold N weight; ring

private def arcs (X Q : ℕ) : Set ℝ :=
  {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
    ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)}

private theorem arcs_eq (X Q : ℕ) :
    arcs X Q = Set.Icc (0 : ℝ) 1 ∩ majorArcs X Q Q := by
  ext α
  constructor
  · rintro ⟨hα, hα', q, a, hq, hqQ, _, ha, h⟩
    exact ⟨⟨hα, hα'⟩, q, (a : ℤ), hq, by exact_mod_cast hqQ, by simpa using ha,
      by simpa only [Int.cast_natCast] using h⟩
  · rintro ⟨⟨hα, hα'⟩, q, a, hq, hqQ, ha, h⟩
    have hqQ' : q ≤ Q := by exact_mod_cast hqQ
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hδ : 0 ≤ (Q : ℝ) / X := by positivity
    refine ⟨hα, hα', ?_⟩
    by_cases ha₀ : a < 0
    · refine ⟨1, 0, le_rfl, hq.trans hqQ', by omega, by simp, ?_⟩
      have hneg := div_nonpos_of_nonpos_of_nonneg
        (show (a : ℝ) ≤ 0 by exact_mod_cast ha₀.le) hqr.le
      simpa using (abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩ :
        |α - (0 : ℝ)| ≤ (Q : ℝ) / X)
    by_cases haq : (q : ℤ) < a
    · refine ⟨1, 1, le_rfl, hq.trans hqQ', le_rfl, by simp, ?_⟩
      have hbig : (1 : ℝ) ≤ (a : ℝ) / q := (one_le_div hqr).mpr (by exact_mod_cast haq.le)
      simpa using (abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩ :
        |α - (1 : ℝ)| ≤ (Q : ℝ) / X)
    have hz : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_not_gt ha₀)
    refine ⟨q, a.natAbs, hq, hqQ', ?_, ha, ?_⟩
    · exact_mod_cast (show (a.natAbs : ℤ) ≤ q by rw [hz]; exact le_of_not_gt haq)
    · rw [← Int.cast_natCast, hz]
      exact h

private theorem bound (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ (b : ℕ) (C : ℝ), 0 < b ∧ 0 < C ∧ ∀ (X H : ℕ), 4 ≤ X →
      (X : ℝ) ^ (1 / 3 + ε) ≤ H → H ≤ X →
      let Q := Nat.floor (Real.log (X : ℝ) ^ b)
      (∑ k ∈ window X H, ‖majorCoeff X Q k -
        length X k * (singular (max 3 Q) k : ℂ)‖ ^ 2) ≤ C * weight A X H := by
  obtain ⟨c₁, hc₁, hram⟩ := PerelliPintzArithmetic.ramSeries_window_bound
  obtain ⟨c₂, hc₂, hcomp⟩ := log_comparison_window A hA
  let b : ℕ := ⌈8 * A⌉₊ + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hbA : 8 * A ≤ (b : ℝ) := by dsimp [b]; push_cast; linarith [Nat.le_ceil (8 * A)]
  let c := 48 + 48 * c₁ + 3 * c₂
  have hc : 0 < c := by dsimp [c]; positivity
  let error (X H : ℕ) : ℝ :=
    let Q := Nat.floor (Real.log (X : ℝ) ^ b)
    ∑ k ∈ window X H, ‖majorCoeff X Q k - length X k * (singular (max 3 Q) k : ℂ)‖ ^ 2
  have he : ∀ᶠ X : ℕ in atTop, 4 ≤ X → ∀ H : ℕ,
      (X : ℝ) ^ (1 / 3 + ε) ≤ H → H ≤ X → error X H ≤ c * weight A X H := by
    filter_upwards [major_analytic A b hA hb (by linarith)] with X hana hX H hlo hhi
    obtain ⟨hu, hv, hp⟩ := hana hX
    simp_rw [ramSeries_eq] at hp
    let Q := Nat.floor (Real.log (X : ℝ) ^ b)
    have hroot : (X : ℝ) ^ (1 / 3 : ℝ) ≤ H :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega))
        (by linarith : (1 / 3 : ℝ) ≤ 1 / 3 + ε)).trans hlo
    have hσ := hcomp (b : ℝ) X H hbA hX hhi hroot
    simp only [Real.rpow_natCast] at hσ
    exact major_window_of_bounds A X H Q hhi (singular (max 3 Q))
      (PerelliPintzArithmetic.ramSeries Q) _ _ c₁ c₂ hu hv
      (fun k hk => have h := mem_Ioc.mp (mem_filter.mp hk).1
        hp k h.1 (by omega)) (hram X H Q (by omega) hhi hroot) hσ
  obtain ⟨X₀, hlarge⟩ := eventually_atTop.mp he
  obtain ⟨c₀, hsmall⟩ := finite_patch (fun X H => error X H / weight A X H) X₀
  refine ⟨b, max c c₀, hb, hc.trans_le (le_max_left _ _), ?_⟩
  intro X H hX hlo hhi
  change error X H ≤ _
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hH0 : (0 : ℝ) < H := (Real.rpow_pos_of_pos hX0 _).trans_le hlo
  have hw : 0 < weight A X H := by
    unfold weight
    exact mul_pos (mul_pos hH0 (by positivity))
      (Real.rpow_pos_of_pos (by linarith [log_ge_one hX]) _)
  by_cases hx : X₀ ≤ X
  · exact (hlarge X hx hX H hlo hhi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)
  · exact ((div_le_iff₀ hw).mp (hsmall X H (by omega) (by omega))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)

private def statedSum (X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X,
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))

private def statedIntegral (X Q k : ℕ) : ℂ :=
  ∫ α in arcs X Q, (statedSum X α) ^ 2 *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))

private theorem statedIntegral_eq (X Q k : ℕ) : statedIntegral X Q k = majorCoeff X Q k := by
  unfold statedIntegral majorCoeff
  rw [← arcs_eq]
  refine congrArg (MeasureTheory.integral (volume.restrict (arcs X Q))) ?_
  funext α
  have hs (n : ℕ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)) =
      ee ((n : ℝ) * α) := by
    unfold ee
    apply congrArg Complex.exp
    push_cast
    ring
  have ht : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) =
      ee (-(k : ℝ) * α) := by
    unfold ee
    apply congrArg Complex.exp
    push_cast
    ring
  simp only [statedSum, primeSum, hs, ht]

private def statedError (X H Q : ℕ) : ℝ :=
  ∑ k ∈ window X H, ‖statedIntegral X Q k -
    (((2 * (X : ℝ) - (k : ℝ) + 1) * singular (max 3 Q) k : ℝ) : ℂ)‖ ^ 2

private theorem statedError_eq (X H Q : ℕ) :
    statedError X H Q =
      ∑ k ∈ window X H, ‖majorCoeff X Q k - length X k * (singular (max 3 Q) k : ℂ)‖ ^ 2 := by
  unfold statedError
  apply Finset.sum_congr rfl
  intro k _
  rw [statedIntegral_eq]
  simp [length]


end

end ShortIntervalMajorArcProof

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.ShortIntervalMajorArcTruncatedConvolution : (by
  classical
  exact
    ∀ (A ε : ℝ), 0 < A → 0 < ε →
      ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
        ∀ (X H : ℕ),
          4 ≤ X → ((X : ℝ) ^ (((1 : ℝ) / 3) + ε)) ≤ (H : ℝ) → H ≤ X →
          let Q : ℕ := Nat.floor ((Real.log (X : ℝ)) ^ B);
          let P : ℕ := max 3 Q;
          let majorArcs : Set ℝ :=
            {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
              ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
                |α - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / (X : ℝ)};
          let S : ℝ → ℂ := fun α =>
            ∑ n ∈ Finset.Icc 1 X,
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
          let sing : ℕ → ℝ := fun k =>
            2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
                (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
                  (((p : ℝ) - 1) / ((p : ℝ) - 2)));
          (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
            ‖MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume majorArcs)
              (fun α : ℝ =>
                (S α) ^ 2 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) -
              (((2 * (X : ℝ) - (k : ℝ) + 1) * sing k : ℝ) : ℂ)‖ ^ 2) ≤
            C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro A ε hA hε
  obtain ⟨b, C, hb, hC, h⟩ := ShortIntervalMajorArcProof.bound A ε hA hε
  refine ⟨(b : ℝ), C, Nat.cast_pos.mpr hb, hC, ?_⟩
  intro X H hX hlo hhi
  change ShortIntervalMajorArcProof.statedError X H
      (Nat.floor ((Real.log (X : ℝ)) ^ (b : ℝ))) ≤
    C * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A)
  rw [Real.rpow_natCast, ShortIntervalMajorArcProof.statedError_eq]
  simpa only [ShortIntervalMajorArcProof.weight, mul_assoc] using h X H hX hlo hhi
