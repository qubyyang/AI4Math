import Mathlib
import Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

namespace LichtmanParametric

open Finset Filter
open scoped BigOperators

private def oddPrimes (z : ℕ) : Finset ℕ := (Icc 3 z).filter Nat.Prime
private def sievingPrimes (x z : ℕ) : Finset ℕ :=
  (oddPrimes z).filter (fun p => ¬p ∣ x)
private noncomputable def twinFactor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1) ^ 2
private noncomputable def divFactor (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)
private noncomputable def singular (x z : ℕ) : ℝ :=
  2 * (∏ p ∈ oddPrimes z, twinFactor p) *
    ∏ p ∈ (oddPrimes z).filter (fun p => p ∣ x), divFactor p
private noncomputable def primeProduct (z : ℕ) : ℝ :=
  ∏ p ∈ (Icc 2 z).filter Nat.Prime, (1 - 1 / (p : ℝ))

private theorem twinFactor_bounds {p : ℕ} (hp : 3 ≤ p) :
    0 < twinFactor p ∧ twinFactor p ≤ 1 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hh : (1 : ℝ) < ((p : ℝ) - 1)^2 := by nlinarith
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hh),
    sub_le_self _ (by positivity)⟩

private theorem divFactor_ge_one {p : ℕ} (hp : 3 ≤ p) : 1 ≤ divFactor p := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem oddPrimes_ge_three {z p : ℕ} (hp : p ∈ oddPrimes z) : 3 ≤ p :=
  (mem_Icc.mp (mem_filter.mp hp).1).1

private theorem twin_prod_Icc (z : ℕ) (hz : 2 ≤ z) :
    ∏ p ∈ Icc 3 z, twinFactor p = (z : ℝ) / (2 * ((z : ℝ) - 1)) := by
  induction z, hz using Nat.le_induction with
  | base => norm_num [show Icc 3 2 = (∅ : Finset ℕ) by decide]
  | succ z hz ih =>
    have he : Icc 3 (z+1) = insert (z+1) (Icc 3 z) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, prod_insert (by simp), ih]
    have hzr : (2 : ℝ) ≤ z := by exact_mod_cast hz
    unfold twinFactor
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp [show (z : ℝ) ≠ 0 by linarith, show (z : ℝ) - 1 ≠ 0 by linarith]
    ring

private theorem singular_lower (x z : ℕ) (hz : 3 ≤ z) : 1 ≤ singular x z := by
  have hz' : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have h1 : (1 : ℝ)/2 ≤ ∏ p ∈ oddPrimes z, twinFactor p := by
    calc
      _ ≤ (z : ℝ) / (2 * ((z : ℝ) - 1)) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      _ = ∏ p ∈ Icc 3 z, twinFactor p := (twin_prod_Icc z (by omega)).symm
      _ ≤ _ := prod_le_prod_of_subset_of_le_one₀ (filter_subset ..)
        (fun _ hp => (twinFactor_bounds (mem_Icc.mp hp).1).1.le)
        (fun _ hp _ => (twinFactor_bounds (mem_Icc.mp hp).1).2)
  have h2 : 1 ≤ ∏ p ∈ (oddPrimes z).filter (fun p => p ∣ x), divFactor p :=
    Finset.one_le_prod₀ fun _ hp => divFactor_ge_one (oddPrimes_ge_three (mem_filter.mp hp).1)
  unfold singular
  nlinarith [mul_nonneg (show 0 ≤ (∏ p ∈ oddPrimes z, twinFactor p) - 1/2 by linarith)
    (show 0 ≤ (∏ p ∈ (oddPrimes z).filter (fun p => p ∣ x), divFactor p) - 1 by linarith)]

private theorem product_identity (x z : ℕ) (hz : 3 ≤ z) :
    (∏ p ∈ sievingPrimes x z, (1 - 1 / ((p : ℝ) - 1))) =
      primeProduct z * singular x z := by
  have hset : (Icc 2 z).filter Nat.Prime = insert 2 (oddPrimes z) := by
    ext p
    simp only [oddPrimes, mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      rcases eq_or_lt_of_le h₁ with he | he
      · exact Or.inl he.symm
      · exact Or.inr ⟨⟨he, h₂⟩, h₃⟩
    · rintro (rfl | ⟨⟨h₁, h₂⟩, h₃⟩)
      · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, h₂⟩, h₃⟩
  have hr : primeProduct z * singular x z =
       (∏ p ∈ oddPrimes z, ((1 - 1 / (p : ℝ)) * twinFactor p)) *
        ∏ p ∈ (oddPrimes z).filter (fun p => p ∣ x), divFactor p := by
    unfold primeProduct singular
    rw [hset, prod_insert (by simp [oddPrimes]), prod_mul_distrib]
    push_cast
    ring
  rw [hr, ← prod_filter_not_mul_prod_filter (oddPrimes z) (fun p => p ∣ x)
    (fun p => (1 - 1 / (p : ℝ)) * twinFactor p), mul_assoc, ← prod_mul_distrib]
  have ha : (∏ p ∈ (oddPrimes z).filter (fun p => p ∣ x),
        (1 - 1 / (p : ℝ)) * twinFactor p * divFactor p) = 1 := by
    apply prod_eq_one
    intro p hp
    have hpr : (3 : ℝ) ≤ p := by
      exact_mod_cast oddPrimes_ge_three (mem_filter.mp hp).1
    unfold twinFactor divFactor
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith,
      show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [ha, mul_one]
  apply prod_congr rfl
  intro p hp
  have hpr : (3 : ℝ) ≤ p := by
    exact_mod_cast oddPrimes_ge_three (mem_filter.mp hp).1
  unfold twinFactor
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

private theorem divFactor_le_exp {p : ℕ} (hp : 3 ≤ p) :
    divFactor p ≤ Real.exp (1 / ((p : ℝ) - 2)) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have heq : divFactor p = 1 + 1 / ((p : ℝ) - 2) := by
    unfold divFactor
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [heq]
  exact (Real.add_one_le_exp _).trans_eq' (add_comm _ _)

private theorem singular_compare {x P z : ℕ} (hx : 0 < x) (hP : 3 ≤ P) (hPz : P ≤ z) :
    singular x z ≤ singular x P *
      Real.exp (Real.log x / (((P : ℝ) - 1) * Real.log (P : ℝ))) := by
  classical
  have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hlogs : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  let base := (oddPrimes P).filter (fun p => p ∣ x)
  let all := (oddPrimes z).filter (fun p => p ∣ x)
  let tail := all \ base
  have hmono : oddPrimes P ⊆ oddPrimes z := by
    intro p hp
    obtain ⟨hi,hc⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,hb.trans hPz⟩,hc⟩
  have hbase : base ⊆ all := filter_subset_filter _ hmono
  have htail (p) (hp : p ∈ tail) : p ∣ x ∧ P < p ∧ p.Prime := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hp
    obtain ⟨hmp, hd⟩ := mem_filter.mp hm
    obtain ⟨hi, hprime⟩ := mem_filter.mp hmp
    refine ⟨hd, lt_of_not_ge (fun h => hn (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h⟩,hprime⟩,hd⟩)),hprime⟩
  have htail_sub : tail ⊆ x.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(htail p hp).2.2,(htail p hp).1,hx.ne'⟩
  have hprod_dvd : (∏ p ∈ tail, p) ∣ x :=
    (prod_dvd_prod_of_subset tail x.primeFactors id htail_sub).trans (Nat.prod_primeFactors_dvd x)
  have hcard : (tail.card : ℝ) * Real.log (P : ℝ) ≤ Real.log x := by
    have hpower : (P : ℝ) ^ tail.card ≤ (x : ℝ) := by
      calc
        _ = ∏ _p ∈ tail, (P : ℝ) := (prod_const _).symm
        _ ≤ ∏ p ∈ tail, (p : ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro p hp
          exact_mod_cast (htail p hp).2.1.le
        _ ≤ _ := by
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd hx hprod_dvd
    exact (Real.log_pow _ _).symm.trans_le (Real.log_le_log (by positivity) hpower)
  have htail_bound : (∏ p ∈ tail, divFactor p) ≤
      Real.exp (Real.log x / (((P : ℝ) - 1) * Real.log (P : ℝ))) := by
    calc
      _ ≤ ∏ p ∈ tail, Real.exp (1 / ((P : ℝ) - 1)) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          exact zero_le_one.trans (divFactor_ge_one (by have := (htail p hp).2.1; omega))
        · intro p hp
          have hpp : (P : ℝ) + 1 ≤ (p : ℝ) := by
            exact_mod_cast (show P+1 ≤ p from (htail p hp).2.1)
          refine (divFactor_le_exp (by have := (htail p hp).2.1; omega)).trans ?_
          exact Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      _ = Real.exp ((tail.card : ℝ) / ((P : ℝ) - 1)) := by
        rw [← Real.exp_sum, sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm, ← div_div]
        exact div_le_div_of_nonneg_right ((le_div_iff₀ hlogs).mpr hcard) (by linarith)
  have htwin : (∏ p ∈ oddPrimes z, twinFactor p) ≤ ∏ p ∈ oddPrimes P, twinFactor p :=
    prod_le_prod_of_subset_of_le_one₀ hmono
      (fun _ hp => (twinFactor_bounds (oddPrimes_ge_three hp)).1.le)
      (fun _ hp _ => (twinFactor_bounds (oddPrimes_ge_three hp)).2)
  have htwin' : 0 ≤ ∏ p ∈ oddPrimes z, twinFactor p :=
    prod_nonneg fun _ hp => (twinFactor_bounds (oddPrimes_ge_three hp)).1.le
  have hbase' : 0 ≤ ∏ p ∈ base, divFactor p :=
    prod_nonneg fun _ hp => zero_le_one.trans (divFactor_ge_one
      (oddPrimes_ge_three (mem_filter.mp hp).1))
  change 2 * (∏ p ∈ oddPrimes z, twinFactor p) * (∏ p ∈ all, divFactor p) ≤
    2 * (∏ p ∈ oddPrimes P, twinFactor p) * (∏ p ∈ base, divFactor p) * _
  have he : (∏ p ∈ all, divFactor p) =
      (∏ p ∈ base, divFactor p) * ∏ p ∈ tail, divFactor p := by
    rw [mul_comm]
    exact (prod_sdiff hbase).symm
  rw [he, ← mul_assoc]
  calc
    _ ≤ (2 * (∏ p ∈ oddPrimes z, twinFactor p) * (∏ p ∈ base, divFactor p)) *
          Real.exp (Real.log x / (((P : ℝ) - 1) * Real.log (P : ℝ))) :=
      mul_le_mul_of_nonneg_left htail_bound (by positivity)
    _ ≤ _ := by gcongr

open scoped Topology Asymptotics

private def primes (x : ℕ) : Finset ℕ := (Icc 2 x).filter Nat.Prime
private noncomputable def cutoff (a : ℝ) (x : ℕ) : ℕ := ⌊(x : ℝ) ^ a⌋₊
private noncomputable def truncation (x : ℕ) : ℕ := max 3 ⌊Real.log (x : ℝ)⌋₊

private theorem cast_top : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem log_top : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp cast_top

private theorem prime_count_limit :
    Tendsto (fun x : ℕ => (primes x).card * Real.log (x : ℝ) / x) atTop (𝓝 1) := by
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 1) (a := 1) (by simp)).comp cast_top
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at h
  apply h.congr
  intro x
  simp only [Function.comp_apply, Nat.floor_natCast, Nat.modEq_one, and_true]
  have hs : (Ioc 0 x).filter Nat.Prime = primes x := by
    ext p
    simp only [primes, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨_,hpx⟩,hp⟩
      exact ⟨⟨hp.two_le,hpx⟩,hp⟩
    · rintro ⟨⟨hp2,hpx⟩,hp⟩
      exact ⟨⟨by omega,hpx⟩,hp⟩
  rw [hs]

private theorem cutoff_top {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => cutoff a x - 1) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have h := ((tendsto_rpow_atTop ha).comp cast_top).eventually_ge_atTop ((n + 1 : ℕ) : ℝ)
  filter_upwards [h] with x hx
  change ((n + 1 : ℕ) : ℝ) ≤ (x : ℝ)^a at hx
  have := Nat.le_floor hx
  change n ≤ cutoff a x - 1
  unfold cutoff
  omega

private theorem log_cutoff_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => Real.log ((cutoff a x - 1 : ℕ) : ℝ) / Real.log (x : ℝ))
      atTop (𝓝 a) := by
  have hlow : Tendsto (fun x : ℕ => a - Real.log 2 / Real.log (x : ℝ))
      atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop log_top :
      Tendsto (fun x : ℕ => Real.log 2 / Real.log (x : ℝ)) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [((tendsto_rpow_atTop ha).comp cast_top).eventually_ge_atTop 4,
      eventually_ge_atTop (2 : ℕ)] with x hpow hx
    change 4 ≤ (x : ℝ)^a at hpow
    have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hlog := Real.log_pos hx'
    have hc : 1 ≤ cutoff a x := Nat.le_floor (by norm_num; linarith)
    have hcf := Nat.lt_floor_add_one ((x : ℝ)^a)
    have hsub : ((cutoff a x - 1 : ℕ) : ℝ) = (cutoff a x : ℝ) - 1 := Nat.cast_sub hc
    have hle : (x : ℝ)^a / 2 ≤ ((cutoff a x - 1 : ℕ) : ℝ) := by
      rw [hsub]
      change (x : ℝ)^a < (cutoff a x : ℝ) + 1 at hcf
      linarith
    have hl := Real.log_le_log (by positivity : 0 < (x : ℝ)^a / 2) hle
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by positivity)] at hl
    rw [le_div_iff₀ hlog, sub_mul, div_mul_cancel₀ _ hlog.ne']
    linarith
  · filter_upwards [(cutoff_top ha).eventually_ge_atTop 2,
      eventually_ge_atTop (2 : ℕ)] with x hc hx
    have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hlog := Real.log_pos hx'
    have hc' : (0 : ℝ) < ((cutoff a x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < cutoff a x - 1 by omega)
    have hbound : ((cutoff a x - 1 : ℕ) : ℝ) ≤ (x : ℝ)^a :=
      (by exact_mod_cast Nat.sub_le (cutoff a x) 1 : ((cutoff a x - 1 : ℕ) : ℝ) ≤ (cutoff a x : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hl := Real.log_le_log hc' hbound
    rw [Real.log_rpow (by positivity)] at hl
    exact (div_le_iff₀ hlog).mpr hl

private theorem truncation_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in atTop, truncation x ≤ cutoff a x - 1 := by
  have hl := ((isLittleO_log_rpow_atTop ha).bound
    (show (0 : ℝ) < 1/2 by norm_num))
  filter_upwards [cast_top.eventually hl, (cutoff_top ha).eventually_ge_atTop 3,
    ((tendsto_rpow_atTop ha).comp cast_top).eventually_ge_atTop 4,
    eventually_ge_atTop (2 : ℕ)] with x hl hc hpow hx
  change 4 ≤ (x : ℝ)^a at hpow
  change ‖Real.log (x : ℝ)‖ ≤ (1 / 2) * ‖(x : ℝ)^a‖ at hl
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg _
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (by positivity)] at hl
  refine max_le hc (Nat.floor_le_of_le ?_)
  have hcf := Nat.lt_floor_add_one ((x : ℝ)^a)
  have h₁ : 1 ≤ cutoff a x := by omega
  rw [Nat.cast_sub h₁, Nat.cast_one]
  change (x : ℝ)^a < (cutoff a x : ℝ) + 1 at hcf
  linarith

private theorem tail_limit :
    Tendsto (fun x : ℕ => Real.exp
      (Real.log (x : ℝ) / (((truncation x : ℝ) - 1) * Real.log (truncation x : ℝ))))
      atTop (𝓝 1) := by
  have hp : Tendsto (fun x : ℕ => (truncation x : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [log_top.eventually_ge_atTop (b + 1)] with x hx
    have he := Nat.lt_floor_add_one (Real.log (x : ℝ))
    have hle : (⌊Real.log (x : ℝ)⌋₊ : ℝ) ≤ truncation x := by
      exact_mod_cast (le_max_right 3 ⌊Real.log (x : ℝ)⌋₊)
    linarith
  have hh : Tendsto (fun x : ℕ => 2 / Real.log (truncation x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hp)
  have ht : Tendsto (fun x : ℕ => Real.log (x : ℝ) /
      (((truncation x : ℝ) - 1) * Real.log (truncation x : ℝ))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun x => by
        have hP : (3 : ℝ) ≤ truncation x := by exact_mod_cast (le_max_left 3 ⌊Real.log (x : ℝ)⌋₊)
        exact div_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by linarith)
          (Real.log_nonneg (by linarith)))
    · filter_upwards [log_top.eventually_ge_atTop 4] with x hx
      have hP : (3 : ℝ) ≤ truncation x := by exact_mod_cast (le_max_left 3 ⌊Real.log (x : ℝ)⌋₊)
      have he := Nat.lt_floor_add_one (Real.log (x : ℝ))
      have hle : (⌊Real.log (x : ℝ)⌋₊ : ℝ) ≤ truncation x := by
        exact_mod_cast (le_max_right 3 ⌊Real.log (x : ℝ)⌋₊)
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by linarith))
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ht

private theorem cutoff_error_limit {a : ℝ} (ha : a < 1) :
    Tendsto (fun x : ℕ => (cutoff a x : ℝ) * (Real.log (x : ℝ))^2 / (x : ℝ))
      atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by linarith : 0 < 1-a))
    |>.tendsto_div_nhds_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.comp cast_top)
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    dsimp only [Function.comp_apply, Pi.div_apply]
    calc
      _ ≤ (x : ℝ)^a * (Real.log (x : ℝ))^2 / x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
          (sq_nonneg _)) hx'.le
      _ = _ := by
        have hmul : (x : ℝ)^a * (x : ℝ)^(1-a) = x := by
          rw [← Real.rpow_add hx', show a + (1-a) = 1 by ring, Real.rpow_one]
        change (x : ℝ)^a * (Real.log (x : ℝ))^2 / x =
          (Real.log (x : ℝ)) ^ (2 : ℝ) / (x : ℝ)^(1-a)
        rw [Real.rpow_ofNat, div_eq_div_iff hx'.ne' (Real.rpow_pos_of_pos hx' _).ne']
        rw [mul_right_comm, hmul, mul_comm]



open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple

private def goldbach (x : ℕ) : Finset ℕ := (primes x).filter (fun p => (x-p).Prime)
private def sievingProduct (x z : ℕ) : ℕ := ∏ p ∈ sievingPrimes x z, p

private theorem sieve_prime_mem {p x z : ℕ} (hp : p ∈ sievingPrimes x z) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ z ∧ ¬p ∣ x := by
  simpa [sievingPrimes, oddPrimes, and_assoc, and_left_comm, and_comm] using hp

private theorem sievingProduct_squarefree (x z : ℕ) : Squarefree (sievingProduct x z) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (sieve_prime_mem hp).1 (sieve_prime_mem hq).1).mpr hpq)
  · exact fun p hp => (sieve_prime_mem hp).1.squarefree

private theorem sievingProduct_factors (x z : ℕ) :
    (sievingProduct x z).primeFactors = sievingPrimes x z :=
  Nat.primeFactors_prod fun _ hp => (sieve_prime_mem hp).1

private theorem sievingProduct_coprime (x z : ℕ) : (sievingProduct x z).Coprime x :=
  Nat.Coprime.prod_left fun _ hp =>
    (sieve_prime_mem hp).1.coprime_iff_not_dvd.mpr (sieve_prime_mem hp).2.2.2

private noncomputable def sieve (x z : ℕ) : BoundingSieve where
  support := (primes x).image (fun p => x-p)
  prodPrimes := sievingProduct x z
  prodPrimes_squarefree := sievingProduct_squarefree x z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (primes x).card
  nu := GoldbachRoughFifth.progressionDensity
  nu_mult := GoldbachRoughFifth.progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [GoldbachRoughFifth.progressionDensity_prime hp]
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hpd := by
    have hmem : p ∈ sievingPrimes x z := by
      rw [← sievingProduct_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp,hpd,(sievingProduct_squarefree x z).ne_zero⟩
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (sieve_prime_mem hmem).2.1
    rw [GoldbachRoughFifth.progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

private theorem prime_reflect_inj (x : ℕ) : Set.InjOn (fun p => x-p) (primes x) := by
  intro a ha b hb he
  have ha' := (mem_Icc.mp (mem_filter.mp ha).1).2
  have hb' := (mem_Icc.mp (mem_filter.mp hb).1).2
  change x-a = x-b at he
  omega

private theorem sieve_rem (x z d : ℕ) :
    (sieve x z).rem d =
      (((Icc 2 x).filter (fun p => p.Prime ∧ d ∣ x-p)).card : ℝ) -
        (primes x).card / (d.totient : ℝ) := by
  change (∑ m ∈ (primes x).image (fun p => x-p), if d ∣ m then (1 : ℝ) else 0) -
    (d.totient : ℝ)⁻¹ * (primes x).card = _
  rw [sum_image (prime_reflect_inj x), ← sum_filter]
  simp only [primes, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  ring

private theorem goldbach_count_le_sifted (x z : ℕ) :
    ((goldbach x).card : ℝ) ≤ ((z+1 : ℕ) : ℝ) + (sieve x z).siftedSum := by
  let small := (goldbach x).filter (fun p => x-p ≤ z)
  let large := (goldbach x).filter (fun p => ¬x-p ≤ z)
  have hinj : ∀ s : Finset ℕ, s ⊆ goldbach x → Set.InjOn (fun p => x-p) s :=
    fun s hs => (prime_reflect_inj x).mono (hs.trans (filter_subset _ _))
  have hs : small.card ≤ z+1 := by
    rw [← card_image_of_injOn (hinj small (filter_subset _ _)), ← card_range (z+1)]
    apply card_le_card
    rintro _ hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  have hl : (large.card : ℝ) ≤ (sieve x z).siftedSum := by
    change (large.card : ℝ) ≤
      ∑ m ∈ (primes x).image (fun p => x-p),
        if (sievingProduct x z).Coprime m then (1 : ℝ) else 0
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (show large.card ≤ _ from by
      rw [← card_image_of_injOn (hinj large (filter_subset _ _))]
      apply card_le_card
      intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      obtain ⟨hp', hz⟩ := mem_filter.mp hp
      obtain ⟨hpp, hprime⟩ := mem_filter.mp hp'
      apply mem_filter.mpr
      refine ⟨mem_image_of_mem _ hpp, Nat.Coprime.prod_left fun q hq => ?_⟩
      have hq' := sieve_prime_mem hq
      refine hq'.1.coprime_iff_not_dvd.mpr fun hd => ?_
      rcases hprime.eq_one_or_self_of_dvd q hd with he | he
      · omega
      · omega)
  have hc : small.card + large.card = (goldbach x).card :=
    card_filter_add_card_filter_not (s := goldbach x) (fun p => x-p ≤ z)
  have hc' : (small.card : ℝ) + (large.card : ℝ) = (goldbach x).card := by exact_mod_cast hc
  have hs' : (small.card : ℝ) ≤ ((z+1 : ℕ) : ℝ) := by exact_mod_cast hs
  linarith

private noncomputable def remainder (x : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 x, if d.Coprime x then
    w d * ((((Icc 2 x).filter (fun p => p.Prime ∧ d ∣ x-p)).card : ℝ) -
      (primes x).card / (d.totient : ℝ))
    else 0

set_option maxHeartbeats 2000000 in
private theorem rosser_finite {x z D : ℕ} (hD : 1 < D) (hDx : D ≤ x) (hzD : z < D) :
    let w := upperRosserWeight (sievingProduct x z) D
    (sieve x z).siftedSum ≤ (primes x).card * (sieve x z).mainSum w + |remainder x w| := by
  intro w
  let S := sieve x z
  let Q := sievingProduct x z
  have hcert : IsUpperRosserCertificate Q D :=
    upperRosserWeight_certificate (sievingProduct_squarefree x z)
      (sievingProduct_squarefree x z).ne_zero hD (by
        rw [sievingProduct_factors]
        exact fun p hp => lt_of_le_of_lt (sieve_prime_mem hp).2.2.1 hzD)
  have hs := siftedSum_le_sum_of_upperMoebiusOn (S := S) w hcert
  change S.siftedSum ≤ ∑ d ∈ Q.divisors, w d * S.multSum d at hs
  have hsum : (∑ d ∈ Q.divisors, w d * S.multSum d) =
      S.totalMass * S.mainSum w + ∑ d ∈ Q.divisors, w d * S.rem d := by
    rw [BoundingSieve.mainSum]
    change _ = S.totalMass * (∑ d ∈ Q.divisors, w d * S.nu d) + _
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.rem]
    ring
  have hrem : (∑ d ∈ Q.divisors, w d * S.rem d) = remainder x w := by
    let B := Q.divisors.filter (fun d => d < D)
    have hsub : B ⊆ Icc 1 x := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,
        ((mem_filter.mp hd).2.le).trans hDx⟩
    have hzero (d : ℕ) (hd : d ∉ B) : w d = 0 := by
      unfold w upperRosserWeight
      have hn : ¬ (d ∈ Q.divisors ∧ d < D ∧ UpperRosserAdmissible D d) :=
        fun h => hd (mem_filter.mpr ⟨h.1,h.2.1⟩)
      exact ite_eq_right hn
    calc
      _ = ∑ d ∈ B, w d * S.rem d := by
        symm
        apply sum_subset (filter_subset _ _)
        intro d _ hd
        rw [hzero d hd, zero_mul]
      _ = ∑ d ∈ Icc 1 x, w d * S.rem d := by
        apply sum_subset hsub
        intro d _ hd
        rw [hzero d hd, zero_mul]
      _ = remainder x w := by
        unfold remainder
        apply sum_congr rfl
        intro d _
        by_cases hd : d ∈ Q.divisors
        · have hcop := (sievingProduct_coprime x z).coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
          rw [ite_eq_left hcop, show S.rem d = _ from sieve_rem x z d]
        · have hw := hzero d (fun hh => hd (mem_filter.mp hh).1)
          rw [hw, zero_mul]
          split <;> simp
  rw [hsum,hrem] at hs
  exact hs.trans (add_le_add_right (le_abs_self _) _)

private theorem sieve_local :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ x z, HasDimensionOneLocalProductBound (sieve x z) K := by
  obtain ⟨J, _, hJ⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left .., ?_⟩
  intro x z u v hu huv
  let B := (sievingPrimes x z).filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) < v)
  have hp (p) (h : p ∈ B) := sieve_prime_mem (mem_filter.mp h).1
  have h₁ := hJ B (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩)
    u v hu huv (fun _ h => (mem_filter.mp h).2)
  have h₂ : 0 < Real.log u := Real.log_pos (by linarith)
  have h₃ : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  change (∏ p ∈ (sievingProduct x z).primeFactors.filter
    (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) < v),
      (1 - GoldbachRoughFifth.progressionDensity p)⁻¹) ≤ _
  rw [sievingProduct_factors]
  change (∏ p ∈ B, (1 - GoldbachRoughFifth.progressionDensity p)⁻¹) ≤ _
  calc
    _ = ∏ p ∈ B, (1 - 1/((p:ℝ)-1))⁻¹ := by
      exact prod_congr rfl fun p h => by rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
    _ ≤ _ := h₁.trans (by gcongr; exact le_max_right _ _)

private theorem sieve_product_eq {x z : ℕ} (hz : 4 ≤ z) :
    suzukiVProduct (sieve x (z-1)) (z : ℝ) =
      primeProduct (z-1) * singular x (z-1) := by
  change (∏ p ∈ (sievingProduct x (z-1)).primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
    (1 - GoldbachRoughFifth.progressionDensity p)) = _
  rw [sievingProduct_factors, filter_eq_self.mpr, ← product_identity x (z-1) (by omega)]
  · exact prod_congr rfl fun p hp => by
      rw [GoldbachRoughFifth.progressionDensity_prime (sieve_prime_mem hp).1]
  · intro p hp
    have := (sieve_prime_mem hp).2.2.1
    exact_mod_cast (show p < z by omega)

private theorem mertens_limit :
    Tendsto (fun z : ℕ => primeProduct z * Real.log (z : ℝ)) atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  obtain ⟨M, g, C, hC, hg, hM⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main (inferInstance : DecidablePred Nat.Prime)
  have hg' : g = Real.eulerMascheroniConstant := tendsto_nhds_unique hg Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.harmonic_tendsto
  subst g
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have ht := log_top.eventually_gt_atTop (C/δ)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.and (eventually_ge_atTop (3 : ℕ)))
  refine ⟨n, fun z hz => ?_⟩
  obtain ⟨hlarge, hz3⟩ := hn z hz
  have hlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hm := (hM z hz3).2.2
  change |primeProduct z - Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)| ≤ _ at hm
  rw [Real.dist_eq]
  calc
    _ = |primeProduct z - Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)| * Real.log (z : ℝ) := by
      have h := abs_mul (primeProduct z - Real.exp (-Real.eulerMascheroniConstant) / Real.log (z : ℝ)) (Real.log (z : ℝ))
      rw [sub_mul, div_mul_cancel₀ _ hlog.ne', abs_of_pos hlog] at h
      exact h
    _ ≤ (C / (Real.log (z : ℝ))^2) * Real.log (z : ℝ) :=
      mul_le_mul_of_nonneg_right hm hlog.le
    _ = C / Real.log (z : ℝ) := by field_simp
    _ < δ := (div_lt_iff₀ hlog).mpr (by
      have h := (div_lt_iff₀ hδ).mp hlarge
      linarith)

private theorem prelim {a : ℝ} (ha : 0 < a) (ha' : a < 1) (C : ℝ) (hC : 0 < C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
    let z := cutoff a x
    let y := z - 1
    let t := Real.log (x : ℝ)
    let T := Real.exp (t / (((truncation x : ℝ) - 1) * Real.log (truncation x : ℝ)))
    (z : ℝ) + (primes x).card * ((Real.exp Real.eulerMascheroniConstant + ε * a / (2 * Real.exp (-Real.eulerMascheroniConstant))) *
      (primeProduct y * (k * T))) + C * (x : ℝ) / t^3 ≤ (1/a + ε) * k * x / t^2 := by
  let δ := ε * a / (2 * Real.exp (-Real.eulerMascheroniConstant))
  let f := fun x : ℕ => (cutoff a x : ℝ) * (Real.log (x : ℝ))^2 / x
  let g := fun x : ℕ => (Real.exp Real.eulerMascheroniConstant + δ) *
    ((primes x).card * Real.log (x : ℝ) / x) *
    (primeProduct (cutoff a x - 1) * Real.log ((cutoff a x - 1 : ℕ) : ℝ)) *
    Real.exp (Real.log (x : ℝ) / (((truncation x : ℝ) - 1) * Real.log (truncation x : ℝ))) /
    (Real.log ((cutoff a x - 1 : ℕ) : ℝ) / Real.log (x : ℝ))
  let e := fun x : ℕ => C / Real.log (x : ℝ)
  have hf : Tendsto f atTop (𝓝 0) := cutoff_error_limit ha'
  have hgl : Tendsto g atTop (𝓝
      (((Real.exp Real.eulerMascheroniConstant + δ) * 1 * Real.exp (-Real.eulerMascheroniConstant) * 1) / a)) :=
    (((prime_count_limit.const_mul _).mul (mertens_limit.comp (cutoff_top ha))).mul tail_limit).div
      (log_cutoff_limit ha) ha.ne'
  have heq : ((Real.exp Real.eulerMascheroniConstant + δ) * 1 * Real.exp (-Real.eulerMascheroniConstant) * 1) / a = 1/a + ε/2 := by
    have hEuler : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_one, mul_one, add_mul, hEuler]
    dsimp [δ]
    field_simp [ha.ne', (Real.exp_pos (-Real.eulerMascheroniConstant)).ne']
  rw [heq] at hgl
  have he : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop log_top
  have hfge : ∀ x, 0 ≤ f x := fun _ => by dsimp [f]; positivity
  have hege : ∀ x, 0 ≤ e x := fun _ => div_nonneg hC.le (Real.log_natCast_nonneg _)
  have hh : ∀ᶠ x in atTop, f x + g x + e x < 1/a + ε := by
    have h := (hf.add hgl).add he
    simp only [zero_add, add_zero] at h
    exact h.eventually_lt_const (show 1/a + ε/2 < 1/a + ε by linarith)
  filter_upwards [hh, eventually_ge_atTop (2 : ℕ), (cutoff_top ha).eventually_ge_atTop 3]
    with x hsum hx hy
  intro k hk z y t T
  have hxR : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have ht : 0 < t := Real.log_pos hxR
  have hyR : (1 : ℝ) < y := by exact_mod_cast (show 1 < cutoff a x - 1 by omega)
  have hlogy : Real.log (y : ℝ) ≠ 0 := (Real.log_pos hyR).ne'
  have hpos : 0 < (x : ℝ)/t^2 := div_pos (by linarith) (by positivity)
  have hsum' : f x + g x*k + e x ≤ (1/a + ε)*k := by
    calc
      _ ≤ (f x + g x + e x)*k := by
        nlinarith [mul_nonneg (hfge x) (sub_nonneg.mpr hk),
          mul_nonneg (hege x) (sub_nonneg.mpr hk)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum.le (zero_le_one.trans hk)
  have hscale := mul_le_mul_of_nonneg_right hsum' hpos.le
  have hident : (f x + g x*k + e x) * ((x : ℝ)/t^2) =
      (z : ℝ) + (primes x).card * ((Real.exp Real.eulerMascheroniConstant + δ) *
        (primeProduct y * (k * T))) + C * (x : ℝ) / t^3 := by
    dsimp only [f,g,e]
    change ((z : ℝ) * t^2 / x +
      ((Real.exp Real.eulerMascheroniConstant + δ) * ((primes x).card * t / x) *
         (primeProduct y * Real.log (y : ℝ)) * T / (Real.log (y : ℝ) / t)) * k + C/t) *
      ((x : ℝ)/t^2) = _
    field_simp [ht.ne',hlogy,show (x : ℝ) ≠ 0 by linarith]
  rw [hident] at hscale
  exact hscale.trans_eq (by ring)

set_option maxHeartbeats 2000000 in
private theorem rosser_global {x y D : ℕ} (hD : 1 < D) (hy : y < D) :
    let w := upperRosserWeight (sievingProduct x y) D
    ∀ n : ℕ, 1 ≤ n → (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, w d := by
  intro w n hn
  let Q := sievingProduct x y
  have hcert : IsUpperRosserCertificate Q D :=
    upperRosserWeight_certificate (sievingProduct_squarefree x y)
      (sievingProduct_squarefree x y).ne_zero hD (by
        change ∀ p ∈ (sievingProduct x y).primeFactors, p < D
        rw [sievingProduct_factors]
        exact fun p hp => (sieve_prime_mem hp).2.2.1.trans_lt hy)
  have hg := upperRosserWeight_divisor_sum hcert (Nat.gcd_dvd_right n Q)
  have heq : (∑ d ∈ (Nat.gcd n Q).divisors, w d) = ∑ d ∈ n.divisors, w d := by
    apply sum_subset
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left n Q),
        (Nat.ne_of_gt hn)⟩
    · intro d hd hg'
      unfold w upperRosserWeight
      exact ite_eq_right fun hh => hg' (Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hh.1),
          Nat.gcd_ne_zero_left (Nat.ne_of_gt hn)⟩)
  rw [heq] at hg
  split_ifs with hn1
  · simpa [hn1] using hg
  · exact (show (0 : ℝ) ≤ if n.gcd Q = 1 then 1 else 0 by split <;> norm_num).trans hg

set_option maxHeartbeats 6000000 in
private theorem prove_bound {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {C : ℝ} (hC : 0 < C)
    (hdist : ∀ N (w : ℕ → ℝ), 16 ≤ N →
      (∀ d, |w d| ≤ 1) →
      (∀ d : ℕ, ((2*N : ℕ) : ℝ)^θ < (d : ℝ) → w d = 0) →
      (∀ n : ℕ, 1 ≤ n →
        (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, w d) →
      |remainder (2*N) w| ≤ C * ((2*N : ℕ) : ℝ) / (Real.log ((2*N : ℕ) : ℝ))^3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ((goldbach (2*N)).card : ℝ) ≤
        (2/θ + ε) * singular (2*N) (truncation (2*N)) * ((2*N : ℕ) : ℝ) /
          (Real.log ((2*N : ℕ) : ℝ))^2 := by
  let a := θ/2
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 1 := by dsimp [a]; linarith
  let δ := ε * a / (2 * Real.exp (-Real.eulerMascheroniConstant))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K,hK,hKL⟩ := sieve_local
  obtain ⟨D₀,hmain⟩ := CentralUpperSieve.upper_at_two hK hδ
  have hbig := (cutoff_top ha).eventually_ge_atTop (max D₀ 3)
  have hev := (hbig.and (truncation_small ha)).and (prelim ha ha' C hC ε hε)
  have htwo : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  obtain ⟨M,hM⟩ := eventually_atTop.mp (htwo.eventually hev)
  refine ⟨max M 16, le_max_right _ _, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
  let x := 2*N
  let z := cutoff a x
  let y := z-1
  let D := z^2
  let Q := sievingProduct x y
  let S := sieve x y
  let w := upperRosserWeight Q D
  have ⟨⟨hybig, hPz⟩, hcap⟩ := hM N ((le_max_left _ _).trans hN)
  change max D₀ 3 ≤ y at hybig
  change truncation x ≤ y at hPz
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hz : 4 ≤ z := by dsimp [y] at hybig; omega
  have hzD : z ≤ D := by
    dsimp [D]
    exact Nat.le_self_pow (by decide) z
  have hy : y < D := (show y < z by dsimp [y]; omega).trans_le hzD
  have hD : 1 < D := (show 1 < z by omega).trans_le hzD
  have hD₀ : D₀ ≤ D := (le_max_left D₀ 3).trans (hybig.trans hy.le)
  have hpow : (D : ℝ) ≤ (x : ℝ)^θ := by
    change ((z^2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow, ← Real.rpow_natCast _ 2]
    calc
      _ ≤ ((x : ℝ)^a) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (by positivity), show a * 2 = θ by dsimp [a]; ring]
  have hDx : D ≤ x := by
    exact_mod_cast hpow.trans ((Real.rpow_le_rpow_of_exponent_le hxR hθ1.le).trans_eq (Real.rpow_one _))
  have hsupport (d : ℕ) (hd : (x : ℝ)^θ < (d : ℝ)) : w d = 0 := by
    unfold w upperRosserWeight
    exact ite_eq_right fun hh => (not_lt_of_ge (hpow.trans hd.le))
      (by exact_mod_cast hh.2.1)
  have hglob := rosser_global (x := x) (y := y) (D := D) hD hy
  have herr := hdist N w hN16 (abs_upperRosserWeight_le_one Q D) hsupport hglob
  have hlevel : ⌈(D : ℝ) ^ (1/2 : ℝ)⌉₊ = z := by
    change ⌈((z^2 : ℕ) : ℝ) ^ (1/2 : ℝ)⌉₊ = z
    rw [Nat.cast_pow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _), Nat.ceil_natCast]
  have hmain' := hmain D hD₀ S (hKL x y)
  dsimp only at hmain'
  rw [hlevel] at hmain'
  have hp (p) (hm : p ∈ S.prodPrimes.primeFactors) : p < z := by
    change p ∈ (sievingProduct x y).primeFactors at hm
    rw [sievingProduct_factors] at hm
    have := (sieve_prime_mem hm).2.2.1
    dsimp [y] at this
    omega
  have hm := hmain' (by omega) hp
  change S.mainSum w ≤ (Real.exp Real.eulerMascheroniConstant + δ) * suzukiVProduct S (z : ℝ) at hm
  have hprod : suzukiVProduct S (z : ℝ) = primeProduct y * singular x y :=
    sieve_product_eq hz
  rw [hprod] at hm
  have hsc := singular_compare (show 0 < x by omega) (le_max_left _ _) hPz
  have hv : 0 ≤ primeProduct y := by
    apply prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hupper := rosser_finite hD hDx hy
  dsimp only at hupper
  change S.siftedSum ≤ (primes x).card * S.mainSum w + |remainder x w| at hupper
  have hg := goldbach_count_le_sifted x y
  change ((goldbach x).card : ℝ) ≤ ((y+1 : ℕ) : ℝ) + S.siftedSum at hg
  have hyz : ((y+1 : ℕ) : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast (show y+1 ≤ z by dsimp [y]; omega)
  have haθ : 1/a = 2/θ := by
    dsimp [a]
    field_simp [hθ0.ne']
  have hm' := hm.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsc hv) (show 0 ≤ Real.exp Real.eulerMascheroniConstant + δ by positivity))
  have hbound := (hg.trans (add_le_add hyz hupper)).trans
    (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)) herr) _)
  rw [← haθ]
  rw [← add_assoc] at hbound
  exact hbound.trans (hcap (singular x (truncation x)) (singular_lower x _ (le_max_left ..)))

private theorem classical_ite_eq {α : Type} (p : Prop) [d : Decidable p] (u v : α) :
    @ite α p (Classical.propDecidable p) u v = @ite α p d u v :=
  congrArg (fun i => @ite α p i u v) (Subsingleton.elim _ _)

private theorem classical_filter_eq (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    @Finset.filter ℕ p (fun a => Classical.propDecidable (p a)) s = s.filter p :=
  Finset.filter_congr_decidable s p _

end LichtmanParametric

open LichtmanParametric

theorem Conjectures.Goldbach.SynthLichtmanPascadiParametricGoldbachUpperBound : (letI := Classical.propDecidable;
∀ (θ : ℝ), (1 : ℝ) / 2 < θ → θ < 1 →
  (∀ (A : ℝ), 0 < A →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (N : ℕ) (lam_up : ℕ → ℝ), 16 ≤ N →
        (∀ d : ℕ, |lam_up d| ≤ 1) →
        (∀ d : ℕ, ((2 * N : ℕ) : ℝ) ^ θ < (d : ℝ) → lam_up d = 0) →
        (∀ n : ℕ, 1 ≤ n →
          (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ Nat.divisors n, lam_up d) →
        |∑ d ∈ Finset.Icc 1 (2 * N),
          if Nat.Coprime d (2 * N) then
            lam_up d * ((((Finset.Icc 2 (2 * N)).filter
              (fun p : ℕ => Nat.Prime p ∧ d ∣ (2 * N - p))).card : ℝ) -
              (((Finset.Icc 2 (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))
          else 0| ≤ C * ((2 * N : ℕ) : ℝ) / ((Real.log ((2 * N : ℕ) : ℝ)) ^ A)) →
  ∀ (ε : ℝ), 0 < ε →
    ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let P : ℕ := max 3 (Nat.floor (Real.log ((2 * N : ℕ) : ℝ)));
        let sing : ℝ :=
          2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
              (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ (2 * N)),
                (((p : ℝ) - 1) / ((p : ℝ) - 2)));
        (((Finset.Icc 2 (2 * N)).filter
          (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (2 * N - p))).card : ℝ) ≤
          ((2 / θ) + ε) * sing * ((2 * N : ℕ) : ℝ) / ((Real.log ((2 * N : ℕ) : ℝ)) ^ 2)) := by
  intro θ hθ hθ' hdist ε hε
  obtain ⟨C,hC,hCbound⟩ := hdist 3 (by norm_num)
  have hbound := prove_bound (by linarith : 0 < θ) hθ' hC (by
    intro N w hN hw hs hg
    have hg' (n : ℕ) (hn : 1 ≤ n) :
        @ite ℝ (n = 1) (Classical.propDecidable (n = 1)) 1 0 ≤
          ∑ d ∈ Nat.divisors n, w d := by
      rw [classical_ite_eq]
      exact hg n hn
    simpa only [remainder, primes, Real.rpow_ofNat, classical_ite_eq, classical_filter_eq] using
      hCbound N w hN hw hs hg') ε hε
  simpa only [goldbach, primes, singular, truncation, oddPrimes, twinFactor, divFactor,
    Finset.filter_filter, classical_filter_eq] using hbound
