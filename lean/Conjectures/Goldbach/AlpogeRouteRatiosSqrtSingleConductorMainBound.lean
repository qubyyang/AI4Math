import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainContours
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Principal
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid

namespace SingleConductorReindex

theorem hasSum_multiples {r : ℕ} (hr : 0 < r) {g : ℕ → ℂ} {L : ℂ}
    (hg : HasSum (fun k : ℕ => g (r*k)) L) :
    HasSum (fun h : ℕ => if r ∣ h then g h else 0) L := by
  let times (k : ℕ) := r*k
  let f (h : ℕ) := if r ∣ h then g h else 0
  have hinj : Function.Injective times := fun _ _ h => Nat.mul_left_cancel hr h
  have hoff (h : ℕ) (hh : h ∉ Set.range times) : f h = 0 := by
    apply ite_eq_right
    intro hd
    obtain ⟨k, hk⟩ := hd
    exact hh ⟨k, hk.symm⟩
  have heq : f ∘ times = fun k : ℕ => g (r*k) := by
    funext k
    exact ite_eq_left (dvd_mul_right r k)
  apply (hinj.hasSum_iff hoff).mp
  rw [heq]
  exact hg

theorem summable_and_tsum_multiples {r : ℕ} (hr : 0 < r) {g : ℕ → ℂ}
    (hg : Summable (fun k : ℕ => g (r*k))) :
    Summable (fun h : ℕ => if r ∣ h then g h else 0) ∧
      (∑' h : ℕ, if r ∣ h then g h else 0) = ∑' k : ℕ, g (r*k) := by
  have h := hasSum_multiples hr hg.hasSum
  exact ⟨h.summable, h.tsum_eq⟩

theorem summable_and_tsum_multiples_succ {r : ℕ} (hr : 0 < r) {g : ℕ → ℂ}
    (h₀ : g 0 = 0) (hg : Summable (fun k : ℕ => g (r*(k+1)))) :
    Summable (fun h : ℕ => if r ∣ h then g h else 0) ∧
      (∑' h : ℕ, if r ∣ h then g h else 0) = ∑' k : ℕ, g (r*(k+1)) := by
  have hfull : Summable (fun k : ℕ => g (r*k)) := (summable_nat_add_iff 1).mp hg
  have hshift := hfull.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, mul_zero, h₀, zero_add] at hshift
  obtain ⟨hs, he⟩ := summable_and_tsum_multiples hr hfull
  exact ⟨hs, he.trans hshift.symm⟩

end SingleConductorReindex

namespace SingleConductorBudget

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem compare (q : ℕ) (hq : 2 ≤ q) (G : ℕ → ℝ) (main E : ℝ)
    (herr : ∀ d ∈ q.divisors, |G d - (d : ℝ) * main| ≤ E) :
    |∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ) * G d| ≤
      (∑ d ∈ q.divisors, 1 / (d : ℝ)) * E := by
  have hzero : ((↑μ : ArithmeticFunction ℝ) * ↑ζ) q = 0 := by
    rw [coe_moebius_mul_coe_zeta, one_apply_ne (show q ≠ 1 by omega)]
  rw [coe_mul_zeta_apply] at hzero
  change (∑ d ∈ q.divisors, (μ d : ℝ)) = 0 at hzero
  have hcancel : (∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ) * ((d : ℝ) * main)) = 0 := by
    calc
      _ = (∑ d ∈ q.divisors, (μ d : ℝ)) * main := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
        rw [← mul_assoc, div_mul_cancel₀ _ hdpos.ne']
      _ = 0 := by rw [hzero, zero_mul]
  have hsplit : (∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ) * (G d - (d : ℝ) * main)) =
      ∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ) * G d := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hcancel, sub_zero]
  rw [← hsplit, Finset.sum_mul]
  calc
    _ ≤ ∑ d ∈ q.divisors, |(μ d : ℝ) / (d : ℝ) * (G d - (d : ℝ) * main)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hμ : |(μ d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
      exact mul_le_mul (div_le_div_of_nonneg_right hμ (Nat.cast_nonneg d))
        (herr d hd) (abs_nonneg _) (by positivity)

theorem grid_bound (N q : ℕ) (hq : 2 ≤ q) (G : ℕ → ℝ) (J : ℝ)
    (herr : ∀ d ∈ q.divisors,
      |G d - ((N : ℝ) * d / q) * J| ≤ 20 * Real.exp 20 * (1 + Real.log (N : ℝ))) :
    |∑ d ∈ q.divisors, (μ d : ℝ) / (d : ℝ) * G d| ≤
      (∑ d ∈ q.divisors, 1 / (d : ℝ)) * (20 * Real.exp 20 * (1 + Real.log (N : ℝ))) := by
  apply compare q hq G ((N : ℝ) / q * J)
  intro d hd
  rw [show (d : ℝ) * ((N : ℝ) / q * J) = ((N : ℝ) * d / q) * J by ring]
  exact herr d hd

end SingleConductorBudget

open Complex MeasureTheory
namespace SingleConductorBound

theorem series_bound (N q : ℕ) (hq : 2 ≤ q) (hqd : q ∣ N) (hN : 0 < N)
    (coeff S : ℕ → ℂ) (SS : ℕ → ℝ) (F : ℝ → ℝ)
    (hS : ∀ h, S h = (SS h : ℂ))
    (hSmul : ∀ r h : ℕ, r ∣ q → r ≠ 0 → S (r*h) = S h)
    (hcoeff : ∀ h, ((q:ℂ)/(q.totient:ℂ))^2 * S h *
        (∑ d ∈ q.divisors, if q/d ∣ h then (ArithmeticFunction.moebius d:ℂ)/(d:ℂ) else 0) = coeff h)
    (hgrid : ∀ y : ℝ, 1 ≤ y →
      Summable (fun h : ℕ => SS h * F ((h:ℝ)/y)) ∧
      |(∑' h : ℕ, SS h * F ((h:ℝ)/y)) - y*(∫ u in Set.Ioi (0:ℝ), F u)| ≤
        20*Real.exp 20*(1+Real.log y)) :
    ‖∑' h : ℕ, coeff h * (F ((h : ℝ)/N):ℂ)‖ ≤
      ((q : ℝ)/(q.totient : ℝ))^2 * (∑ d ∈ q.divisors, 1/(d : ℝ)) *
      20 * Real.exp 20 * (1 + Real.log (N : ℝ)) := by
  let J := ∫ u in Set.Ioi (0:ℝ), F u
  let r : ℕ → ℕ := fun d => q/d
  let y : ℕ → ℝ := fun d => (N:ℝ)/(r d:ℝ)
  let G : ℕ → ℝ := fun d => ∑' h : ℕ, SS h * F ((h:ℝ)/y d)
  let g : ℕ → ℂ := fun h => S h * (F ((h:ℝ)/N):ℂ)
  let m : ℕ → ℂ := fun d => (ArithmeticFunction.moebius d:ℂ)/(d:ℂ)
  let c : ℂ := ((q:ℂ)/(q.totient:ℂ))^2
  let R : ℝ := ((q:ℝ)/(q.totient:ℝ))^2
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast hN
  have hq₀ : 0 < q := by omega
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq₀
  have hqN : q ≤ N := Nat.le_of_dvd hN hqd
  have hr (d : ℕ) (hd : d ∈ q.divisors) : 0 < r d :=
    Nat.div_pos (Nat.le_of_dvd hq₀ (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
  have hrR (d : ℕ) (hd : d ∈ q.divisors) : 0 < (r d:ℝ) := by exact_mod_cast hr d hd
  have hrd (d : ℕ) (hd : d ∈ q.divisors) : r d ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hy (d : ℕ) (hd : d ∈ q.divisors) : 1 ≤ y d := by
    have hle : r d ≤ N := (Nat.le_of_dvd hq₀ (hrd d hd)).trans hqN
    exact (le_div_iff₀ (hrR d hd)).mpr (by simpa using (show (r d:ℝ) ≤ N by exact_mod_cast hle))
  have hrows (d : ℕ) (hd : d ∈ q.divisors) :
      HasSum (fun h : ℕ => if r d ∣ h then g h else 0) (G d:ℂ) := by
    apply SingleConductorReindex.hasSum_multiples (hr d hd)
    have hs := Complex.hasSum_ofReal.mpr (hgrid (y d) (hy d hd)).1.hasSum
    apply hs.congr_fun
    intro k
    have hre : ((r d*k:ℕ):ℝ)/N = (k:ℝ)/y d := by
      dsimp [y]
      rw [Nat.cast_mul, div_div_eq_mul_div]
      ring
    dsimp only [g]
    rw [hSmul (r d) k (hrd d hd) (hr d hd).ne', hS k, hre, Complex.ofReal_mul]
  have hsum : HasSum
      (fun h : ℕ => ∑ d ∈ q.divisors, m d * (if r d ∣ h then g h else 0))
      (∑ d ∈ q.divisors, m d * (G d:ℂ)) :=
    hasSum_sum (fun d hd => (hrows d hd).mul_left (m d))
  have hterm (h : ℕ) :
      c * (∑ d ∈ q.divisors, m d * (if r d ∣ h then g h else 0)) =
        coeff h * (F ((h:ℝ)/N):ℂ) := by
    have he : (∑ d ∈ q.divisors, m d * (if r d ∣ h then g h else 0)) =
        (∑ d ∈ q.divisors, if r d ∣ h then m d else 0) * g h := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun d _ => by split_ifs <;> simp)
    have hc := hcoeff h
    change c * S h * (∑ d ∈ q.divisors, if r d ∣ h then m d else 0) = coeff h at hc
    rw [he, ← hc]
    dsimp only [g]
    ring
  have hs : HasSum (fun h : ℕ => coeff h * (F ((h:ℝ)/N):ℂ))
      (c * ∑ d ∈ q.divisors, m d * (G d:ℂ)) :=
    (hsum.mul_left c).congr_fun (fun h => (hterm h).symm)
  have herr (d : ℕ) (hd : d ∈ q.divisors) :
      |G d-((N:ℝ)*(d:ℝ)/q)*J| ≤ 20*Real.exp 20*(1+Real.log (N:ℝ)) := by
    have hyr : y d = (N:ℝ)*(d:ℝ)/q := by
      have hmul : (r d:ℝ)*(d:ℝ) = q := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      apply (div_eq_div_iff (hrR d hd).ne' hqR.ne').mpr
      rw [← hmul]
      ring
    rw [← hyr]
    have hr₁ : (1 : ℝ) ≤ r d := by exact_mod_cast hr d hd
    have hyN : y d ≤ (N:ℝ) := (div_le_iff₀ (hrR d hd)).mpr (by nlinarith only [hr₁,hN₀])
    exact (hgrid (y d) (hy d hd)).2.trans (by gcongr)
  have hscalar := SingleConductorBudget.grid_bound N q hq G J herr
  have hcast : c * (∑ d ∈ q.divisors, m d * (G d:ℂ)) =
      ((R * ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d:ℝ)/(d:ℝ)*G d : ℝ):ℂ) := by
    dsimp [c, R, m]
    push_cast
    rfl
  rw [hs.tsum_eq, hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _)).trans_eq (by ring)

end SingleConductorBound

open Finset GouOddCoefficient GouSingularNormalization

namespace SingleConductorPrunedSeries

noncomputable def C (q : ℕ) : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def SS (q h : ℕ) : ℝ :=
  let b : ℕ := if Even q then 1 else 2
  if b ∣ h then (b : ℝ) * C q * (∑ d ∈ (h / b).divisors.filter (fun d => d.Coprime q),
    PositiveDivisors.a d) else 0

private theorem ratio_expand (q n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, ratio q p) =
      ∑ d ∈ n.divisors.filter (fun d => d.Coprime q), PositiveDivisors.a d := by
  classical
  let primes := n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ q)
  let divisors := (n.divisors.filter (fun d => d.Coprime q)).filter (fun d => Odd d ∧ Squarefree d)
  let decode := fun s : Finset ℕ => ∏ p ∈ s, p
  have hsub {s : Finset ℕ} (hs : s ∈ primes.powerset) : s ⊆ n.primeFactors :=
    (mem_powerset.mp hs).trans (filter_subset _ _)
  have hdvd {s : Finset ℕ} (hs : s ∈ primes.powerset) : decode s ∣ n :=
    (prod_dvd_prod_of_subset s n.primeFactors id (hsub hs)).trans (Nat.prod_primeFactors_dvd n)
  have hfac {s : Finset ℕ} (hs : s ∈ primes.powerset) : (decode s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hsub hs hp)
  have hproperty {s : Finset ℕ} (hs : s ∈ primes.powerset) {p : ℕ} (hp : p ∈ s) :
      2 < p ∧ ¬ p ∣ q := (mem_filter.mp (mem_powerset.mp hs hp)).2
  have hodd {s : Finset ℕ} (hs : s ∈ primes.powerset) : Odd (decode s) := by
    apply Nat.coprime_two_right.mp
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply (Nat.prime_of_mem_primeFactors (hsub hs hp)).coprime_iff_not_dvd.mpr
    exact Nat.not_dvd_of_pos_of_lt (by decide) (hproperty hs hp).1
  have hsq {s : Finset ℕ} (hs : s ∈ primes.powerset) : Squarefree (decode s) := by
    have h := Nat.squarefree_prod_primeFactors (decode s)
    rw [hfac hs] at h
    exact h
  have hcop {s : Finset ℕ} (hs : s ∈ primes.powerset) : (decode s).Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (hsub hs hp)).coprime_iff_not_dvd.mpr (hproperty hs hp).2
  calc
    _ = ∏ p ∈ primes, (1 + 1 / ((p : ℝ) - 2)) := by
      dsimp only [primes]
      rw [prod_filter]
      apply prod_congr rfl
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      by_cases h : 2 < p ∧ ¬ p ∣ q
      · have hR : (2 : ℝ) < p := by exact_mod_cast h.1
        simp only [ratio, hp', true_and, ite_eq_left h]
        field_simp [sub_ne_zero.mpr hR.ne']
        ring
      · simp [ratio, hp', h]
    _ = ∑ s ∈ primes.powerset, ∏ p ∈ s, 1 / ((p : ℝ) - 2) := prod_one_add _
    _ = ∑ d ∈ divisors, PositiveDivisors.a d := by
      apply sum_bij' (fun s _ => decode s) (fun d _ => d.primeFactors)
      · intro s hs
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd hs, hn⟩, hcop hs⟩,
          hodd hs, hsq hs⟩
      · intro d hd
        obtain ⟨hd', ho, _⟩ := mem_filter.mp hd
        obtain ⟨hdiv, hc⟩ := mem_filter.mp hd'
        have hdiv' := (Nat.mem_divisors.mp hdiv).1
        apply mem_powerset.mpr
        intro p hp
        have hg := PositiveDivisors.good_of_odd ho hp
        exact mem_filter.mpr ⟨Nat.primeFactors_mono hdiv' hn hp, hg.2,
          fun hpq => (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨p, hg.1, Nat.dvd_of_mem_primeFactors hp, hpq⟩) hc⟩
      · exact fun _ hs => hfac hs
      · exact fun _ hd => Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.2
      · intro s hs
        rw [PositiveDivisors.a, ite_eq_left ⟨hodd hs, hsq hs⟩, hfac hs]
    _ = _ := by
      dsimp only [divisors]
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h : Odd d ∧ Squarefree d
      · rw [ite_eq_left h]
      · simp [PositiveDivisors.a, h]

private theorem ratio_twice (q n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ (2 * n).primeFactors, ratio q p) = ∏ p ∈ n.primeFactors, ratio q p := by
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hn, Nat.prime_two.primeFactors,
    singleton_union]
  by_cases h : 2 ∈ n.primeFactors
  · rw [insert_eq_of_mem h]
  · rw [prod_insert h, show ratio q 2 = 1 by simp [ratio], one_mul]

theorem scoeff_eq (q h : ℕ) : GouSingularSeries.scoeff q h = (SS q h : ℂ) := by
  classical
  by_cases hh : h = 0
  · subst h
    simp [SS]
  rw [GouSingularSeries.scoeff_eq, ← constant_cast, GouOddCoefficient.coeff,
    ArithmeticFunction.prodPrimeFactors_apply hh, ← Complex.ofReal_prod]
  change (C q : ℂ) * ((∏ p ∈ h.primeFactors, ratio q p : ℝ) : ℂ) *
    (twoFactor q h : ℂ) = (SS q h : ℂ)
  unfold SS twoFactor
  by_cases hq : Even q
  · have h2q := hq.two_dvd
    simp [hq, h2q, ratio_expand q h hh]
  · have h2q : ¬ 2 ∣ q := fun h => hq (even_iff_two_dvd.mpr h)
    by_cases h2h : 2 ∣ h
    · have hhcopy : 2 ∣ h := h2h
      obtain ⟨n, hn⟩ := hhcopy
      have hn' : n ≠ 0 := fun h => hh (by simp [hn, h])
      rw [ite_eq_right h2q, ite_eq_left h2h, ite_eq_right hq, ite_eq_left h2h]
      rw [hn, ratio_twice q n hn', ratio_expand q n hn', show 2 * n / 2 = n by omega]
      push_cast
      ring
    · simp [hq, h2q, h2h]

end SingleConductorPrunedSeries

/- The Mellin and contour lemmas below are adapted from
AlpogeRouteRatiosSqrtMainContourProjection, commit
69218dc43 of the Goldbach proof repository, Apache-2.0. -/

open scoped Topology Classical
open Complex Set MeasureTheory Filter
open GouExactSelector GouSelectorTransform GouEulerKernel GouEulerContinuation
  GouReciprocalKernel GouDirichletCoefficients GouConductorProjection GouMainSeries

namespace SingleConductorMain
noncomputable section

private def sinc (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

private def w (x : ℝ) : ℂ := ((Real.exp (20 * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)

private theorem w_eq_weight : w = weight := by
  funext x
  have hs : sinc x = Real.sinc (Real.pi * (x - 1)) := by
    by_cases hx : x = 1
    · simp [sinc, hx]
    · rw [sinc, ite_eq_right hx,
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp only [w, weight, GouExactSelector.select, hs]

private def M2 (z : ℂ) : ℂ := ((Real.pi / 8 : ℝ) : ℂ) * mellin weight (z + 2)

private def F2 (x : ℝ) : ℂ := ((Real.pi / 8 : ℝ) : ℂ) * (x : ℂ) ^ (2 : ℕ) * weight x

private theorem M2_eq_M (z : ℂ) : M2 z = ((Real.pi / 8 : ℝ) : ℂ) * M (z + 1) := by
  unfold M2 M
  congr 2
  ring

private theorem F2_continuous : Continuous F2 :=
  (continuous_const.mul (Complex.continuous_ofReal.pow 2)).mul weight_continuous

private theorem F2_mellin (z : ℂ) : mellin F2 z = M2 z := by
  have he : F2 = fun x : ℝ => ((Real.pi / 8 : ℝ) : ℂ) * ((x : ℂ) ^ (2 : ℂ) • weight x) := by
    funext x
    simp only [F2, smul_eq_mul, Complex.cpow_two]
    ring
  rw [he]
  unfold mellin
  have hpull : (fun t : ℝ => (t : ℂ) ^ (z - 1) • (((Real.pi / 8 : ℝ) : ℂ) * ((t : ℂ) ^ (2 : ℂ) • weight t))) =
      fun t : ℝ => ((Real.pi / 8 : ℝ) : ℂ) * ((t : ℂ) ^ (z - 1) • ((t : ℂ) ^ (2 : ℂ) • weight t)) := by
    funext t; simp only [smul_eq_mul]; ring
  rw [hpull, MeasureTheory.integral_const_mul]
  change ((Real.pi / 8 : ℝ) : ℂ) * mellin (fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • weight t) z = M2 z
  rw [mellin_cpow_smul]
  unfold M2
  rfl

private theorem F2_convergent {z : ℂ} (hz : -2 < z.re) : MellinConvergent F2 z := by
  have he : F2 = fun x : ℝ => ((Real.pi / 8 : ℝ) : ℂ) • ((x : ℂ) ^ (2 : ℂ) • weight x) := by
    funext x
    simp only [F2, smul_eq_mul, Complex.cpow_two]
    ring
  rw [he]
  have h1 : MellinConvergent (fun x : ℝ => (x : ℂ) ^ (2 : ℂ) • weight x) z := by
    rw [MellinConvergent.cpow_smul]
    exact weight_mellin_convergent (by simpa using (show 0 < z.re + 2 by linarith))
  exact h1.const_smul _

private theorem M2_analytic {z : ℂ} (hz : -2 < z.re) : AnalyticAt ℂ M2 z := by
  have heq : M2 = fun w : ℂ => ((Real.pi / 8 : ℝ) : ℂ) * M (w + 1) := funext M2_eq_M
  rw [heq]
  exact analyticAt_const.mul ((M_analytic (by simp; linarith)).comp (analyticAt_id.add analyticAt_const))

private theorem M2_decay (a b : ℝ) (ha : -2 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      x ∈ Icc a b → 1 ≤ |y| →
        ‖M2 ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * |y| ^ (x + 3 / 2) * Real.exp (-(Real.pi / 3) * |y|) := by
  obtain ⟨C, hC, hbd⟩ := M_decay (a + 1) (b + 1) (by linarith)
  refine ⟨(Real.pi / 8) * C, by positivity, ?_⟩
  intro x y hx hy
  have h1 := hbd (x + 1) y ⟨by linarith [hx.1], by linarith [hx.2]⟩ hy
  have he : ((x : ℂ) + (y : ℂ) * I) + 1 = ((x + 1 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
  rw [M2_eq_M, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), he]
  calc
    (Real.pi / 8) * ‖M (((x + 1 : ℝ) : ℂ) + (y : ℂ) * I)‖
      ≤ (Real.pi / 8) * (C * |y| ^ ((x + 1) + 1 / 2) * Real.exp (-(Real.pi / 3) * |y|)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((Real.pi / 8) * C) * |y| ^ (x + 3 / 2) * Real.exp (-(Real.pi / 3) * |y|) := by
        rw [show (x + 1) + 1 / 2 = x + 3 / 2 by ring]; ring

private theorem poly_seven_exp_decay {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 1 ≤ |y| →
      (1 + |y|) ^ (5 : ℕ) * Real.exp (-c * |y|) ≤ K / (1 + y ^ 2) := by
  have h7 : ∀ t : ℝ, 0 ≤ t → (c * t) ^ 7 / (7 : ℕ).factorial ≤ Real.exp (c * t) := by
    intro t ht
    exact (Finset.single_le_sum (f := fun i : ℕ => (c * t) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg (mul_nonneg hc.le ht) i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (by norm_num : 7 < 8))).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hc.le ht) 8)
  refine ⟨(2 ^ 7 * ((7 : ℕ).factorial : ℝ)) / c ^ 7, by positivity, ?_⟩
  intro y hy
  have h1y : 1 + |y| ≤ 2 * |y| := by linarith
  have h1y2 : 1 + y ^ 2 ≤ 2 * |y| ^ 2 := by nlinarith [sq_abs y]
  have hprod : (1 + |y|) ^ (5 : ℕ) * (1 + y ^ 2) ≤ (2 : ℝ) ^ 7 * |y| ^ 7 := by
    have h5 : (1 + |y|) ^ (5 : ℕ) ≤ (2 * |y|) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h1y 5
    have hm := mul_le_mul h5 h1y2 (by positivity) (by positivity)
    have h6 : (2 * |y|) ^ (5 : ℕ) * (2 * |y| ^ 2) = (2 : ℝ) ^ 6 * |y| ^ 7 := by ring
    rw [h6] at hm
    nlinarith [pow_nonneg (abs_nonneg y) 7]
  have hexp := h7 |y| (abs_nonneg y)
  have hexp' : |y| ^ 7 * Real.exp (-c * |y|) ≤ ((7 : ℕ).factorial : ℝ) / c ^ 7 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hmul : (c * |y|) ^ 7 ≤ Real.exp (c * |y|) * ((7 : ℕ).factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).mp hexp
    rw [mul_pow] at hmul
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    (1 + |y|) ^ (5 : ℕ) * Real.exp (-c * |y|) * (1 + y ^ 2)
      = ((1 + |y|) ^ (5 : ℕ) * (1 + y ^ 2)) * Real.exp (-c * |y|) := by ring
    _ ≤ ((2 : ℝ) ^ 7 * |y| ^ 7) * Real.exp (-c * |y|) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = (2 : ℝ) ^ 7 * (|y| ^ 7 * Real.exp (-c * |y|)) := by ring
    _ ≤ (2 : ℝ) ^ 7 * (((7 : ℕ).factorial : ℝ) / c ^ 7) :=
        mul_le_mul_of_nonneg_left hexp' (by positivity)
    _ = (2 ^ 7 * ((7 : ℕ).factorial : ℝ)) / c ^ 7 := by ring

private theorem M2_vertical {a : ℝ} (ha : -2 < a) (ha2 : a ≤ 3 / 2) :
    VerticalIntegrable M2 a := by
  obtain ⟨B, hB, hM⟩ := M2_decay a a ha
  obtain ⟨K, hK, hbd⟩ := poly_seven_exp_decay (show 0 < Real.pi / 3 by positivity)
  apply GouPolynomialDecay.integrable_of_decay (C := B * K) ?_ ?_
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact (M2_analytic (by simpa using ha)).continuousAt.comp (by fun_prop)
  · intro y hy
    have hp : |y| ^ (a + 3 / 2) ≤ (1 + |y|) ^ (5 : ℕ) := by
      calc
        |y| ^ (a + 3 / 2) ≤ |y| ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = |y| ^ (5 : ℕ) := Real.rpow_natCast _ 5
        _ ≤ (1 + |y|) ^ (5 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 5
    calc
      ‖M2 ((a : ℂ) + (y : ℂ) * I)‖
        ≤ B * |y| ^ (a + 3 / 2) * Real.exp (-(Real.pi / 3) * |y|) := hM a y ⟨le_rfl, le_rfl⟩ (by linarith)
      _ ≤ B * (1 + |y|) ^ (5 : ℕ) * Real.exp (-(Real.pi / 3) * |y|) := by gcongr
      _ = B * ((1 + |y|) ^ (5 : ℕ) * Real.exp (-(Real.pi / 3) * |y|)) := by ring
      _ ≤ B * (K / (1 + y ^ 2)) := mul_le_mul_of_nonneg_left (hbd y (by linarith)) hB.le
      _ = (B * K) / (1 + y ^ 2) := by ring

private theorem inversion2 {a x : ℝ} (ha : -2 < a) (ha2 : a ≤ 3 / 2) (hx : 0 < x) :
    mellinInv a M2 x = F2 x := by
  have he : mellin F2 = M2 := funext F2_mellin
  rw [← he]
  apply mellinInv_mellin_eq a F2 hx
  · exact F2_convergent (by simpa using ha)
  · rw [he]; exact M2_vertical ha ha2
  · exact F2_continuous.continuousAt

private theorem F2_nat (k : ℕ) : F2 k = if k = 1 then ((Real.pi / 8 : ℝ) : ℂ) else 0 := by
  simp only [F2, weight, select_nat]
  split_ifs with hk <;> simp [hk]

private theorem inversion_series2 {a : ℕ → ℂ} {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) (hσ2 : σ ≤ 3 / 2)
    (ha : LSeriesSummable a (σ : ℂ)) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x)) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I)) =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x) := by
  let G : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n * (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I)
  have hM : Integrable (fun y : ℝ => M2 ((σ : ℂ) + (y : ℂ) * I)) := M2_vertical (by linarith) hσ2
  have hGc (n : ℕ) : Continuous (G n) := by
    by_cases hn : n = 0
    · simp only [G, hn, LSeries.term_zero, zero_mul]; exact continuous_const
    · have hterm : Continuous (fun y : ℝ => LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n) := by
        simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        exact continuous_const.mul
          (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hn))).continuous).comp (by fun_prop))
      have hxp : Continuous (fun y : ℝ => (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I)) :=
        ((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hx.ne'))).continuous).comp (by fun_prop)
      have hm : Continuous (fun y : ℝ => M2 ((σ : ℂ) + (y : ℂ) * I)) := by
        apply continuous_iff_continuousAt.mpr
        intro y
        exact (M2_analytic (by simp; linarith)).continuousAt.comp (by fun_prop)
      exact (hterm.mul hxp).mul hm
  have hGn (n : ℕ) (y : ℝ) : ‖G n y‖ ≤ (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖) * ‖M2 ((σ : ℂ) + (y : ℂ) * I)‖ := by
    dsimp [G]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have ht : ‖LSeries.term a ((σ : ℂ) + (y : ℂ) * I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    calc
      _ ≤ (‖LSeries.term a (σ : ℂ) n‖ * x ^ σ) * ‖M2 ((σ : ℂ) + (y : ℂ) * I)‖ := by gcongr; exact ht.le
      _ = _ := by ring
  have hGi (n : ℕ) : Integrable (G n) :=
    (hM.norm.const_mul (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖)).mono'
      (hGc n).aestronglyMeasurable (Eventually.of_forall (hGn n))
  have hsum : Summable (fun n : ℕ => ∫ y : ℝ, ‖G n y‖) := by
    have hb : Summable (fun n : ℕ => (x ^ σ * (∫ y : ℝ, ‖M2 ((σ : ℂ) + (y : ℂ) * I)‖)) * ‖LSeries.term a (σ : ℂ) n‖) :=
      ha.norm.mul_left _
    apply hb.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
    have hh := integral_mono (hGi n).norm (hM.norm.const_mul (x ^ σ * ‖LSeries.term a (σ : ℂ) n‖)) (hGn n)
    rw [integral_const_mul] at hh
    convert hh using 1 <;> ring
  have hterm_eq (n : ℕ) :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, G n y) =
        if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x) := by
    by_cases hn : n = 0
    · simp [G, hn]
    · rw [ite_eq_right hn]
      have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hinv := inversion2 (a := σ) (by linarith) hσ2 (div_pos hnR hx)
      unfold mellinInv at hinv
      simp only [Complex.real_smul, smul_eq_mul] at hinv
      have hg : (∫ y : ℝ, G n y) =
          a n * (∫ y : ℝ, (Complex.ofReal ((n : ℝ) / x)) ^ (-((σ : ℂ) + (y : ℂ) * I)) * M2 ((σ : ℂ) + (y : ℂ) * I)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          dsimp [G]
          rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hx.le,
            Complex.ofReal_natCast, Complex.cpow_neg, Complex.cpow_neg]
          simp only [div_eq_mul_inv, inv_inv]
          ring
      rw [hg, ← mul_assoc, mul_comm _ (a n), mul_assoc, hinv]
  have hsumm_int : Summable (fun n : ℕ => ∫ y : ℝ, G n y) :=
    Summable.of_norm_bounded hsum (fun n => MeasureTheory.norm_integral_le_integral_norm _)
  have hsumm_out : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else a n * F2 ((n : ℝ) / x)) := by
    simpa only [hterm_eq] using hsumm_int.mul_left ((1 / (2 * Real.pi) : ℝ) : ℂ)
  refine ⟨hsumm_out, ?_⟩
  have he (y : ℝ) : ∑' n : ℕ, G n y =
      (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I) := by
    have hh := (((ha.of_re_le_re (by simp : (σ : ℂ).re ≤ ((σ : ℂ) + (y : ℂ) * I).re)).hasSum).mul_right
      ((x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I))).mul_right (M2 ((σ : ℂ) + (y : ℂ) * I))
    rw [hh.tsum_eq]
    unfold LSeries
    ring
  have hi : (∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + (y : ℂ) * I) * LSeries a ((σ : ℂ) + (y : ℂ) * I) * M2 ((σ : ℂ) + (y : ℂ) * I)) =
      ∑' n : ℕ, ∫ y : ℝ, G n y := by
    simp_rw [← he]
    exact (integral_tsum_of_summable_integral_norm hGi hsum).symm
  rw [hi, ← tsum_mul_left]
  exact tsum_congr hterm_eq

private def integrand2 (x : ℝ) (q : ℕ) (z : ℂ) : ℂ := (x : ℂ) ^ z * D q z * M2 z
private def regular2 (x : ℝ) (q : ℕ) (z : ℂ) : ℂ := (x : ℂ) ^ z * Dregular q z * M2 z
private def line2 (x a : ℝ) (q : ℕ) : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, integrand2 x q ((a : ℂ) + (y : ℂ) * I))

private theorem integrand2_decay {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u y : ℝ,
      u ∈ Icc δ (3 / 2) → 2 ≤ |y| → ‖integrand2 x q ((u : ℂ) + (y : ℂ) * I)‖ ≤ C / (1 + y ^ 2) := by
  obtain ⟨A, hA, hD⟩ := GouEulerGlobalBound.D_large_bound hδ q
  obtain ⟨B, hB, hM⟩ := M2_decay δ (3 / 2) (by linarith)
  obtain ⟨K, hK, hKbd⟩ := poly_seven_exp_decay (show 0 < Real.pi / 3 by positivity)
  refine ⟨x ^ (3 / 2 : ℝ) * A * B * K, by positivity, ?_⟩
  intro u y hu hy
  have hp : ‖(x : ℂ) ^ ((u : ℂ) + (y : ℂ) * I)‖ ≤ x ^ (3 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
    apply Real.rpow_le_rpow_of_exponent_le hx
    simpa using hu.2
  have hd := hD ((u : ℂ) + (y : ℂ) * I) (by simpa using hu.1) (by simpa using hu.2) (by simpa using hy)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at hd
  have hm := hM u y hu (by linarith)
  have hpow : |y| ^ (u + 3 / 2) ≤ (1 + |y|) ^ (3 : ℕ) := by
    calc
      |y| ^ (u + 3 / 2) ≤ |y| ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hu.2])
      _ = |y| ^ (3 : ℕ) := Real.rpow_natCast _ 3
      _ ≤ (1 + |y|) ^ (3 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 3
  have hm' : ‖M2 ((u : ℂ) + (y : ℂ) * I)‖ ≤ B * (1 + |y|) ^ (3 : ℕ) * Real.exp (-(Real.pi / 3) * |y|) := by
    apply hm.trans; gcongr
  rw [integrand2, norm_mul, norm_mul]
  calc
    _ ≤ (x ^ (3 / 2 : ℝ) * (A * (1 + |y|) ^ 2)) * (B * (1 + |y|) ^ (3 : ℕ) * Real.exp (-(Real.pi / 3) * |y|)) := by gcongr
    _ = (x ^ (3 / 2 : ℝ) * A * B) * ((1 + |y|) ^ (5 : ℕ) * Real.exp (-(Real.pi / 3) * |y|)) := by ring
    _ ≤ (x ^ (3 / 2 : ℝ) * A * B) * (K / (1 + y ^ 2)) := mul_le_mul_of_nonneg_left (hKbd y (by linarith)) (by positivity)
    _ = _ := by ring

private theorem integrand2_vertical {a x : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (ha2 : a ≤ 3 / 2) (hx : 1 ≤ x) (q : ℕ) :
    VerticalIntegrable (integrand2 x q) a := by
  obtain ⟨C, hC, hbd⟩ := integrand2_decay ha hx q
  apply GouPolynomialDecay.integrable_of_decay ?_ (fun y hy => hbd a y ⟨le_rfl, ha2⟩ hy)
  apply continuous_iff_continuousAt.mpr
  intro y
  have hdiff : DifferentiableAt ℂ (integrand2 x q) ((a : ℂ) + (y : ℂ) * I) :=
    (((GouContourIntegrand.power_analytic (by linarith : 0 < x) _).differentiableAt).mul
      (GouContourIntegrand.D_diff q (by simpa using ha) (fun he => ha1 (by simpa using congrArg Complex.re he)))).mul
      (M2_analytic (by simp; linarith)).differentiableAt
  exact hdiff.continuousAt.comp (f := fun y : ℝ => (a : ℂ) + (y : ℂ) * I) (by fun_prop)

private theorem nonprincipal_shift2 {x a b : ℝ} (hx : 1 ≤ x) (ha : 0 < a) (hab : a < b) (hb : b ≤ 3 / 2)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) {q : ℕ} (hq : 1 < q) :
    (∫ y : ℝ, integrand2 x q ((b : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ, integrand2 x q ((a : ℂ) + (y : ℂ) * I) := by
  obtain ⟨C, hC, hdec⟩ := integrand2_decay ha hx q
  have hreg_eq : ∀ {z : ℂ}, 0 < z.re → z ≠ 1 → regular2 x q z = integrand2 x q z := by
    intro z hz hz1
    rw [regular2, integrand2, Dregular_eq q hq (by intro h; rw [h, Complex.zero_re] at hz; linarith) hz1]
  have hreg_an : ∀ {z : ℂ}, 0 < z.re → AnalyticAt ℂ (regular2 x q) z := by
    intro z hz
    exact (((GouContourIntegrand.power_analytic (by linarith : 0 < x) z).mul
      (Dregular_analytic q hz)).mul (M2_analytic (by linarith)))
  have hline_a : (fun y : ℝ => regular2 x q ((a : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => integrand2 x q ((a : ℂ) + (y : ℂ) * I) := by
    funext y; exact hreg_eq (by simpa using ha) (fun h => ha1 (by simpa using congrArg Complex.re h))
  have hline_b : (fun y : ℝ => regular2 x q ((b : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ => integrand2 x q ((b : ℂ) + (y : ℂ) * I) := by
    funext y; exact hreg_eq (by simpa using ha.trans hab) (fun h => hb1 (by simpa using congrArg Complex.re h))
  have hc : ContinuousOn (regular2 x q) {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := fun z hz =>
    (hreg_an (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have hl : Integrable (fun y : ℝ => regular2 x q ((a : ℂ) + (y : ℂ) * I)) := by
    rw [hline_a]; exact integrand2_vertical ha ha1 (hab.le.trans hb) hx q
  have hr : Integrable (fun y : ℝ => regular2 x q ((b : ℂ) + (y : ℂ) * I)) := by
    rw [hline_b]; exact integrand2_vertical (ha.trans hab) hb1 hb hx q
  have hh := GouContourBase.vertical_integral_eq_of_simplePole
    (f := regular2 x q) (g := regular2 x q) (p := (((a + b) / 2 : ℝ) : ℂ)) (r := 0) (A := 2)
    (by simp; linarith : a < (((a + b) / 2 : ℝ) : ℂ).re)
    (by simp; linarith : (((a + b) / 2 : ℝ) : ℂ).re < b) hC.le hc
    (fun z hz _ _ => (hreg_an (ha.trans hz)).differentiableAt)
    (fun z _ _ _ => by simp) hl hr ?_
  · simpa only [hline_a, hline_b, mul_zero, add_zero] using hh
  · intro u hu y hy
    rw [hreg_eq (by simpa using ha.trans_le hu.1) (by
      intro h; have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at hy; norm_num at hy)]
    exact hdec u y ⟨hu.1, hu.2.trans hb⟩ hy

private theorem K_eq_D {q : ℕ} (hq : 0 < q) (z : ℂ) :
    ((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta z *
      (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2 else 1) *
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) = D q z := by
  have hinv := GouFiniteEulerExpansion.inverse_one q hq.ne'
  have hfe : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) = finiteEuler q (1 - z) := by
    unfold finiteEuler
    apply Finset.prod_congr rfl
    intro p _
    congr 2; ring
  unfold D FP GouEulerKernel.F
  rw [hfe, ← hinv, div_eq_mul_inv, inv_pow]
  ring

private theorem coefficient_line (q : ℕ) (hq : 0 < q) {z : ℂ} (hz : 1 < z.re) :
    HasSum (LSeries.term (GouDirichletCoefficients.K q) z) ((q : ℂ)^(-z) * D q z) := by
  apply (GouDirichletCoefficients.coefficient_hasSum q hq hz).congr_fun
  intro h
  by_cases hh : h = 0
  · simp [hh, GouDirichletCoefficients.K]
  · rw [LSeries.term_of_ne_zero hh, div_eq_mul_inv, Complex.cpow_neg]

private theorem F2_eq (u : ℝ) :
    F2 u = (((Real.pi / 8) * u^2 * (w u).re : ℝ) : ℂ) := by
  unfold F2
  rw [← w_eq_weight]
  have hre : ((w u).re : ℂ) = w u := by simp only [w, Complex.ofReal_re]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, hre]

private theorem conduct_inversion {N q : ℕ} (hN : 0 < N) (hq : 1 < q) (hqd : q ∣ N)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) :
    Integrable (fun y : ℝ => integrand2 ((N : ℝ)/q) q ((δ : ℂ)+(y : ℂ)*I)) ∧
    line2 ((N : ℝ)/q) δ q =
      ∑' h : ℕ, GouDirichletCoefficients.K q h * F2 ((h : ℝ)/N) := by
  have hq₀ : 0 < q := by omega
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq₀
  have hNq : 1 ≤ (N : ℝ)/q := by
    apply (le_div_iff₀ hqR).mpr
    simpa only [one_mul] using (show (q : ℝ) ≤ N by exact_mod_cast Nat.le_of_dvd hN hqd)
  have hδ₁ : δ ≠ 1 := by linarith
  have hδ₂ : δ ≤ 3/2 := by linarith
  refine ⟨integrand2_vertical hδ hδ₁ hδ₂ hNq q, ?_⟩
  have hshift := nonprincipal_shift2 hNq hδ (by linarith : δ < 3/2)
    (by rfl : (3/2:ℝ) ≤ 3/2) hδ₁ (by norm_num) hq
  rw [line2, ← hshift]
  have hK : LSeriesSummable (GouDirichletCoefficients.K q) ((3/2:ℝ):ℂ) :=
    (coefficient_line q hq₀ (by norm_num)).summable
  have hInv := (inversion_series2 (x := (N:ℝ)) hNR (by norm_num : (0:ℝ)<3/2) le_rfl hK).2
  have hfun (y : ℝ) :
      integrand2 ((N:ℝ)/q) q (((3/2:ℝ):ℂ)+(y:ℂ)*I) =
        ((N:ℝ):ℂ)^(((3/2:ℝ):ℂ)+(y:ℂ)*I) *
          LSeries (GouDirichletCoefficients.K q) (((3/2:ℝ):ℂ)+(y:ℂ)*I) *
          M2 (((3/2:ℝ):ℂ)+(y:ℂ)*I) := by
    let z : ℂ := ((3/2:ℝ):ℂ)+(y:ℂ)*I
    change integrand2 ((N:ℝ)/q) q z = ((N:ℝ):ℂ)^z * LSeries (GouDirichletCoefficients.K q) z * M2 z
    have hl : LSeries (GouDirichletCoefficients.K q) z = (q:ℂ)^(-z)*D q z :=
      (coefficient_line q hq₀ (by simp [z]; norm_num)).tsum_eq
    have hpow := Complex.div_cpow_ofReal_nonneg hNR.le hqR.le z
    unfold integrand2
    rw [Complex.ofReal_div, hpow, hl, Complex.cpow_neg, div_eq_mul_inv]
    push_cast
    ring
  simp_rw [hfun]
  rw [hInv]
  apply tsum_congr
  intro h
  by_cases hh : h = 0
  · simp [hh, GouDirichletCoefficients.K]
  · rw [ite_eq_right hh]

end
end SingleConductorMain

open SingleConductorMain

set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let a := fun d : ℕ =>
      if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (1 : ℝ)/((p : ℝ)-2) else 0
    let C := fun q : ℕ => ∏' p : ℕ,
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ q then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun (q h : ℕ) =>
      let b : ℕ := if Even q then 1 else 2
      if b ∣ h then (b : ℝ)*C q*(∑ d ∈ (h/b).divisors.filter (fun d => d.Coprime q), a d)
      else 0
    let F : ℝ → ℝ := fun u => (Real.pi/8)*u^2*(w u).re
    let K : ℕ → ℂ → ℂ := fun q z =>
      ((q : ℂ)/(q.totient : ℂ))^2 * riemannZeta z *
        (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (1-2/(p : ℂ)+(p : ℂ)^(-1-z))/(1-1/(p : ℂ))^2 else 1) *
        (∏ p ∈ q.primeFactors, (1-(p : ℂ)^(z-1)))
    ∀ N q : ℕ, 2 ≤ q → q ∣ N → 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
      let z := fun y : ℝ => (δ : ℂ)+(y : ℂ)*Complex.I
      let f := fun y : ℝ => ((N : ℂ)/q)^(z y)*K q (z y)*((Real.pi/8 : ℝ) : ℂ)*mellin w (z y+2)
      MeasureTheory.Integrable f ∧
        ‖(∫ y : ℝ, f y)/((2*Real.pi : ℝ) : ℂ)‖ ≤
        ((q : ℝ)/(q.totient : ℝ))^2*(∑ d ∈ q.divisors, 1/(d : ℝ))*
          20*Real.exp 20*(1+Real.log (N : ℝ))) := by
  classical
  intro sinc w' a C SS F K N q hq hqd hN δ hδ hδ' z f
  have hq₀ : 0 < q := by omega
  have hw : w' = w := rfl
  have hF (u : ℝ) : F2 u = (F u:ℂ) := F2_eq u
  have hgrid (y : ℝ) (hy : 1 ≤ y) :
      Summable (fun h : ℕ => SingleConductorPrunedSeries.SS q h * F ((h:ℝ)/y)) ∧
      |(∑' h : ℕ, SingleConductorPrunedSeries.SS q h * F ((h:ℝ)/y)) -
        y*(∫ u in Set.Ioi (0 : ℝ), F u)| ≤ 20*Real.exp 20*(1+Real.log y) :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid q (by omega) y hy
  have hc (h : ℕ) :
      ((q:ℂ)/(q.totient:ℂ))^2 * GouSingularSeries.scoeff q h *
        (∑ d ∈ q.divisors, if q/d ∣ h then (ArithmeticFunction.moebius d:ℂ)/(d:ℂ) else 0) =
      GouDirichletCoefficients.K q h := by
    simpa only [GouFiniteEulerExpansion.inverse_one q hq₀.ne'] using
      GouDirichletCoefficients.raw_coefficient q h hq₀
  have hbound := SingleConductorBound.series_bound N q hq hqd hN
    (GouDirichletCoefficients.K q) (GouSingularSeries.scoeff q)
    (SingleConductorPrunedSeries.SS q) F (SingleConductorPrunedSeries.scoeff_eq q)
    (fun r h hr hr₀ => GouSingularSeries.scoeff_mul q r h hr hr₀) hc hgrid
  have hline := conduct_inversion hN (by omega : 1 < q) hqd hδ hδ'
  have hf (y : ℝ) : f y = integrand2 ((N:ℝ)/q) q (z y) := by
    change ((N:ℂ)/q)^(z y) * K q (z y) * ((Real.pi/8:ℝ):ℂ) * mellin w' (z y+2) =
      integrand2 ((N:ℝ)/q) q (z y)
    rw [show K q (z y) = D q (z y) from K_eq_D hq₀ (z y), hw, w_eq_weight]
    unfold integrand2 M2
    push_cast
    ring
  have hfe : f = fun y : ℝ => integrand2 ((N:ℝ)/q) q ((δ:ℂ)+(y:ℂ)*I) := funext hf
  rw [hfe]
  refine ⟨hline.1, ?_⟩
  have he : (∫ y : ℝ, integrand2 ((N:ℝ)/q) q ((δ:ℂ)+(y:ℂ)*I)) /
      ((2*Real.pi:ℝ):ℂ) = line2 ((N:ℝ)/q) δ q := by
    unfold line2
    push_cast
    ring
  rw [he, hline.2]
  simpa only [hF] using hbound
