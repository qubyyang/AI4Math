import Mathlib
import Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

namespace PascadiChen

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

private def primes (x : ℕ) : Finset ℕ := (Ico 2 x).filter Nat.Prime
private noncomputable def cutoff (a : ℝ) (x : ℕ) : ℕ := ⌊(x : ℝ) ^ a⌋₊
private noncomputable def truncation (x : ℕ) : ℕ := max 3 ⌊Real.log (x : ℝ)⌋₊

private theorem cast_top : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem log_top : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp cast_top

private theorem prime_count_limit :
    Tendsto (fun x : ℕ => (((Icc 2 x).filter Nat.Prime).card : ℝ) * Real.log (x : ℝ) / x) atTop (𝓝 1) := by
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 1) (a := 1) (by simp)).comp cast_top
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at h
  apply h.congr
  intro x
  simp only [Function.comp_apply, Nat.floor_natCast, Nat.modEq_one, and_true]
  have hs : (Ioc 0 x).filter Nat.Prime = (Icc 2 x).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_Icc]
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

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple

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

private noncomputable def sieve (x z q : ℕ) : BoundingSieve where
  support := ((primes x).filter fun p => q ∣ x-p).image (fun p => x-p)
  prodPrimes := sievingProduct x z
  prodPrimes_squarefree := sievingProduct_squarefree x z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (primes x).card / (q.totient : ℝ)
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
  have ha' := (mem_Ico.mp (mem_filter.mp ha).1).2
  have hb' := (mem_Ico.mp (mem_filter.mp hb).1).2
  change x-a = x-b at he
  omega

private theorem sieve_local :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ x z q, HasDimensionOneLocalProductBound (sieve x z q) K := by
  obtain ⟨J, _, hJ⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left .., ?_⟩
  intro x z q u v hu huv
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

private theorem sieve_product_eq {x z q : ℕ} (hz : 4 ≤ z) :
    suzukiVProduct (sieve x (z-1) q) (z : ℝ) =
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

open Filter MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem at_three : suzukiContinuousUpperFactor 3 = 2 * Real.exp Real.eulerMascheroniConstant / 3 := by
  have hs := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub jr1965Section13HatSourceContract
    (by norm_num : (1:ℝ)<3) (by norm_num : (3:ℝ)≤3)
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract] at hs
  unfold suzukiContinuousUpperFactor
  linarith

theorem upper_at_three {K ε : ℝ} (hK : 2≤K) (hε : 0<ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀≤D → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K →
      let z := ⌈(D:ℝ)^(1/3:ℝ)⌉₊
      2≤z → (∀ p ∈ S.prodPrimes.primeFactors, p<z) →
      S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / 3 + ε)*suzukiVProduct S (z:ℝ) := by
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁,_,h⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_,_,C,_,_,hC,h⟩ := h C₁ le_rfl
  obtain ⟨Dσ,_,hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) 3 (by norm_num)
  obtain ⟨DE,hE⟩ := eventually_atTop.1 (eventually_all_odd_depth_suzuki_error_upper_window
    jr1965Section13HatLayers jr1965Section13HatSourceContract.toSection13HatContract
    (C:=C) (K:=K) (d:=16) (Δ:=1/2) (by linarith) (by norm_num) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊),?_⟩
  intro D hD S hlocal z hz hcut
  have hD2 : 2≤D := by omega
  have hDσ : Dσ ≤ (D:ℝ) := Nat.ceil_le.mp (by omega)
  have hDE : DE ≤ (D:ℝ) := Nat.ceil_le.mp (by omega)
  have hmain := h S K hK hlocal D hD2 3 (by norm_num) (by norm_num)
    (hσ (D:ℝ) hDσ) hz hcut
  have he := (hE _ hDE _ (show Odd (2*S.prodPrimes.primeFactors.card+1)
    from ⟨_,rfl⟩) 3 (by norm_num) (by norm_num)).2
  rw [at_three] at hmain
  have hprod := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S
    (z:=(z:ℝ)) (fun p hp => by exact_mod_cast hcut p hp)
  rw [← hprod] at hmain
  exact hmain.trans (by
    rw [mul_comm (2 * Real.exp _ / 3 + ε)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he.le) (suzukiVProduct_pos _ _).le)


open scoped Classical

private noncomputable def residueError (x d : ℕ) : ℝ :=
  (((primes x).filter (fun p => d ∣ x - p)).card : ℝ) -
    ((primes x).card : ℝ) / (d.totient : ℝ)

private theorem residueError_eq (x d : ℕ) :
    residueError x d =
      (((Ico 2 x).filter (fun p => p.Prime ∧ d ∣ x - p)).card : ℝ) -
        ((primes x).card : ℝ) / (d.totient : ℝ) := by
  rw [residueError, primes, filter_filter]

private theorem sieve_rem (x z q d : ℕ) (hqd : q.Coprime d) :
    (sieve x z q).rem d = residueError x (q * d) := by
  change (∑ m ∈ ((primes x).filter (fun p => q ∣ x - p)).image (fun p => x - p),
    if d ∣ m then (1 : ℝ) else 0) -
    (d.totient : ℝ)⁻¹ * ((primes x).card / (q.totient : ℝ)) = _
  have hinj : Set.InjOn (fun p => x-p) ((primes x).filter (fun p => q ∣ x-p)) :=
    (prime_reflect_inj x).mono (by
      intro p hp
      exact (mem_filter.mp hp).1)
  rw [sum_image hinj, ← sum_filter, filter_filter, residueError, Nat.totient_mul hqd, Nat.cast_mul]
  have he : ((primes x).filter (fun p => q ∣ x-p ∧ d ∣ x-p)) =
      (primes x).filter (fun p => q*d ∣ x-p) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h => hqd.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
  rw [he]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  ring

private theorem sifted_count (x z q : ℕ) :
    (sieve x z q).siftedSum =
      ((((primes x).filter (fun p => q ∣ x-p)).filter
        (fun p => (sievingProduct x z).Coprime (x-p))).card : ℝ) := by
  change (∑ m ∈ ((primes x).filter (fun p => q ∣ x-p)).image (fun p => x - p),
    if (sievingProduct x z).Coprime m then (1 : ℝ) else 0) = _
  have hinj : Set.InjOn (fun p => x-p) ((primes x).filter (fun p => q ∣ x-p)) :=
    (prime_reflect_inj x).mono (by
      intro p hp
      exact (mem_filter.mp hp).1)
  rw [sum_image hinj, ← sum_filter]
  simp

private noncomputable def supportedModuli (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun d => d.Coprime x ∧ (d : ℝ) ≤ (x : ℝ) ^ (5 / 8 : ℝ)

private theorem abs_residue_sum {x : ℕ} (C A : ℝ)
    (h : ∀ (w : ℕ → ℝ), (∀ d, |w d| ≤ 1) →
      (∀ d : ℕ, (x : ℝ) ^ (5 / 8 : ℝ) < (d : ℝ) → w d = 0) →
      |∑ d ∈ Icc 1 x, if d.Coprime x then w d * residueError x d else 0| ≤
        C * x / (Real.log (x : ℝ)) ^ A) :
    ∑ d ∈ supportedModuli x, |residueError x d| ≤
      C * x / (Real.log (x : ℝ)) ^ A := by
  let w : ℕ → ℝ := fun d => if d ∈ supportedModuli x then
    if 0 ≤ residueError x d then 1 else -1 else 0
  have hw (d : ℕ) : |w d| ≤ 1 := by
    by_cases hm : d ∈ supportedModuli x
    · by_cases hn : 0 ≤ residueError x d <;> simp [w, hm, hn]
    · simp [w, hm]
  have hs (d : ℕ) (hd : (x : ℝ) ^ (5 / 8 : ℝ) < (d : ℝ)) : w d = 0 := by
    exact ite_eq_right (fun hm => (not_le_of_gt hd) (mem_filter.mp hm).2.2)
  have hsum : (∑ d ∈ Icc 1 x, if d.Coprime x then w d * residueError x d else 0) =
      ∑ d ∈ supportedModuli x, |residueError x d| := by
    rw [supportedModuli, sum_filter]
    apply sum_congr rfl
    intro d hd
    by_cases hmem : d ∈ supportedModuli x
    · have hm := (mem_filter.mp hmem).2
      by_cases hn : 0 ≤ residueError x d
      · simp [w, hmem, hm.2, hn, abs_of_nonneg hn]
      · simp [w, hmem, hm.2, hn, abs_of_neg (lt_of_not_ge hn)]
    · have hn : ¬ (d.Coprime x ∧ (d : ℝ) ≤ (x : ℝ) ^ (5 / 8 : ℝ)) :=
        fun hh => hmem (mem_filter.mpr ⟨hd, hh⟩)
      simp [hn, w, hmem]
  have hp : 0 ≤ ∑ d ∈ supportedModuli x, |residueError x d| :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hb := h w hw hs
  rw [hsum, abs_of_nonneg hp] at hb
  exact hb

private noncomputable def scale (x : ℕ) : ℝ :=
  singular x (truncation x) * x / Real.log (x : ℝ) ^ 2

private theorem scale_pos {x : ℕ} (hx : 1 < x) : 0 < scale x := by
  have hsing := singular_lower x (truncation x) (le_max_left 3 ⌊Real.log (x : ℝ)⌋₊)
  have hlog := Real.log_pos (show (1 : ℝ) < (x : ℝ) by exact_mod_cast hx)
  have hp : 0 < singular x (truncation x) := lt_of_lt_of_le zero_lt_one hsing
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  unfold scale
  positivity

private theorem singular_lower_compare {x P z : ℕ} (hP : 3 ≤ P) (hPz : P ≤ z) :
    (1 - 1 / ((P : ℝ) - 1)) * singular x P ≤ singular x z := by
  classical
  let base := oddPrimes P
  let all := oddPrimes z
  have hsub : base ⊆ all := by
    intro p hp
    dsimp [base, all, oddPrimes] at hp ⊢
    rw [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hPz⟩, hp.2⟩
  have ht : ∏ p ∈ all \ base, twinFactor p ≥ 1 - 1 / ((P : ℝ) - 1) := by
    have htail : all \ base ⊆ Icc (P + 1) z := by
      intro p hp
      obtain ⟨hpz, hpP⟩ := mem_sdiff.mp hp
      have hpz' := mem_filter.mp hpz
      have hpr := mem_Icc.mp hpz'.1
      exact mem_Icc.mpr ⟨by
        by_contra! hh
        exact hpP (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.1, by omega⟩, hpz'.2⟩),
        hpr.2⟩
    calc
      _ ≤ ∏ p ∈ Icc (P + 1) z, twinFactor p := by
        by_cases hlt : P < z
        · have hbase := twin_prod_Icc z (by omega)
          have hp := twin_prod_Icc P (by omega)
          have hsplit : Icc 3 P ⊆ Icc 3 z := Icc_subset_Icc_right hPz
          have hw := prod_sdiff hsplit (f := twinFactor)
          have he : Icc 3 z \ Icc 3 P = Icc (P + 1) z := by
            ext p
            simp only [Finset.mem_sdiff, mem_Icc]
            omega
          rw [he, hbase, hp] at hw
          have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
          have hz' : (P : ℝ) ≤ z := by exact_mod_cast hPz
          have hden : 0 < 2 * ((P : ℝ) - 1) := by linarith
          have hcoeff : 0 < (P : ℝ) / (2 * ((P : ℝ) - 1)) := by positivity
          apply (le_of_mul_le_mul_right ?_ hcoeff)
          rw [hw]
          calc
            _ ≤ (1 / 2 : ℝ) := by
              have hlo : 0 < (P : ℝ) - 1 := by linarith
              have hstep : (1 - 1 / ((P : ℝ) - 1)) * (P : ℝ) ≤ (P : ℝ) - 1 := by
                calc
                  _ = (P : ℝ) - (P : ℝ) / ((P : ℝ) - 1) := by ring
                  _ ≤ _ := by
                    have hh : (1 : ℝ) ≤ (P : ℝ) / ((P : ℝ) - 1) :=
                      (le_div_iff₀ hlo).mpr (by linarith)
                    linarith
              rw [← mul_div_assoc, div_le_iff₀ hden]
              linarith
            _ ≤ (z : ℝ) / (2 * ((z : ℝ) - 1)) :=
              (le_div_iff₀ (by linarith)).mpr (by linarith)
        · have he : P = z := by omega
          subst z
          simp only [show Icc (P+1) P = ∅ from Icc_eq_empty_of_lt (by omega), prod_empty]
          have hp : (3 : ℝ) ≤ P := by exact_mod_cast hP
          linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ (P : ℝ) - 1)]
      _ ≤ _ := prod_le_prod_of_subset_of_le_one₀ htail
        (fun p hp => (twinFactor_bounds (show 3 ≤ p by have := (mem_Icc.mp hp).1; omega)).1.le)
        (fun p hp _ => (twinFactor_bounds (by have := (mem_Icc.mp hp).1; omega)).2)
  have htwin := prod_sdiff hsub (f := twinFactor)
  have hdiv : ∏ p ∈ base.filter (fun k => k ∣ x), divFactor p ≤
      ∏ p ∈ all.filter (fun k => k ∣ x), divFactor p :=
    prod_le_prod_of_subset_of_one_le₀ (filter_subset_filter _ hsub)
      (fun _ hp => zero_le_one.trans (divFactor_ge_one (oddPrimes_ge_three (mem_filter.mp hp).1)))
      (fun _ hp _ => divFactor_ge_one (oddPrimes_ge_three (mem_filter.mp hp).1))
  have hnn : 0 ≤ ∏ p ∈ base, twinFactor p :=
    prod_nonneg fun p hp => (twinFactor_bounds (oddPrimes_ge_three hp)).1.le
  have hcor : 0 ≤ ∏ p ∈ base.filter (fun k => k ∣ x), divFactor p :=
    prod_nonneg fun _ hp => zero_le_one.trans (divFactor_ge_one (oddPrimes_ge_three (mem_filter.mp hp).1))
  have hP' : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hsmall : 0 ≤ 1 - 1 / ((P : ℝ) - 1) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  unfold singular
  change _ * (2 * base.prod twinFactor * _) ≤ 2 * all.prod twinFactor * _
  rw [← htwin]
  calc
    _ = 2 * ((1 - 1 / ((P : ℝ) - 1)) * base.prod twinFactor) *
        (base.filter fun k => k ∣ x).prod divFactor := by ring
    _ ≤ _ := by
      have htail_nonneg := hsmall.trans ht
      gcongr

private theorem normDensity_limit {a : ℝ} (ha : 0 < a) (q : ℕ → ℕ) :
    Tendsto (fun x => suzukiVProduct (sieve x (cutoff a x - 1) (q x))
      (cutoff a x : ℝ) * Real.log (x : ℝ) / singular x (truncation x)) atTop
        (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / a)) := by
  have hP : Tendsto (fun x : ℕ => (truncation x : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [log_top.eventually_ge_atTop (b + 2)] with x hx
    have h := Nat.lt_floor_add_one (Real.log (x : ℝ))
    have hh : (⌊Real.log (x : ℝ)⌋₊ : ℝ) ≤ truncation x := by
      exact_mod_cast le_max_right 3 ⌊Real.log (x : ℝ)⌋₊
    linarith
  have hlow : Tendsto (fun x : ℕ => 1 - 1 / ((truncation x : ℝ) - 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hP :
      Tendsto (fun x : ℕ => 1 / ((truncation x : ℝ) - 1)) atTop (𝓝 0))
  have hratio : Tendsto (fun x : ℕ => singular x (cutoff a x - 1) /
      singular x (truncation x)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tail_limit
    · filter_upwards [truncation_small ha] with x hx
      have hp := le_max_left 3 ⌊Real.log (x : ℝ)⌋₊
      have hpos : 0 < singular x (truncation x) :=
        lt_of_lt_of_le zero_lt_one (singular_lower x (truncation x) hp)
      apply (le_div_iff₀ hpos).mpr
      exact singular_lower_compare hp hx
    · filter_upwards [truncation_small ha, eventually_ge_atTop (1 : ℕ)] with x hx h1
      have hp := le_max_left 3 ⌊Real.log (x : ℝ)⌋₊
      have hpos : 0 < singular x (truncation x) :=
        lt_of_lt_of_le zero_lt_one (singular_lower x (truncation x) hp)
      apply (div_le_iff₀ hpos).mpr
      rw [mul_comm]
      exact singular_compare (by omega) hp hx
  have hprod := mertens_limit.comp (cutoff_top ha)
  have hh := (hprod.div (log_cutoff_limit ha) ha.ne').mul hratio
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [(cutoff_top ha).eventually_ge_atTop 3, eventually_ge_atTop (2 : ℕ)] with x hz hx
  have hlo : 0 < Real.log (((cutoff a x - 1 : ℕ) : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < cutoff a x - 1 by omega))
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  rw [sieve_product_eq (by omega : 4 ≤ cutoff a x)]
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp


private def sieveDivisors (x z D : ℕ) : Finset ℕ :=
  (sievingProduct x z).divisors.filter (· < D)

private theorem sieve_prime_coprime {x z q d : ℕ} (hq : q.Prime) (hz : z < q)
    (hd : d ∣ sievingProduct x z) : q.Coprime d := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hbad
  have hp : q ∈ (sievingProduct x z).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hbad.trans hd, (sievingProduct_squarefree x z).ne_zero⟩
  rw [sievingProduct_factors] at hp
  exact (not_le_of_gt hz) (sieve_prime_mem hp).2.2.1

private theorem supported_mem {x d : ℕ} (hx : 1 ≤ x) (hd : 0 < d)
    (hc : d.Coprime x) (hpow : (d : ℝ) ≤ (x : ℝ) ^ (5 / 8 : ℝ)) :
    d ∈ supportedModuli x := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hdx : (d : ℝ) ≤ x :=
    hpow.trans ((Real.rpow_le_rpow_of_exponent_le hx' (by norm_num : (5 / 8 : ℝ) ≤ 1)).trans_eq
       (Real.rpow_one _))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, by exact_mod_cast hdx⟩, hc, hpow⟩

private theorem lower_finite {x z D : ℕ} (hx : 1 ≤ x) (hzD : z < D)
    (hD : (D : ℝ) ≤ (x : ℝ) ^ (5 / 8 : ℝ)) :
    let S := sieve x z 1
    let w := lowerRosserWeight S.prodPrimes D
    ((primes x).card : ℝ) * S.mainSum w -
        (∑ d ∈ supportedModuli x, |residueError x d|) ≤ S.siftedSum := by
  intro S w
  have hp (p : ℕ) (hm : p ∈ (sievingProduct x z).primeFactors) : p < D := by
    rw [sievingProduct_factors] at hm
    exact (sieve_prime_mem hm).2.2.1.trans_lt hzD
  have hcert := lowerRosserWeight_certificate (sievingProduct_squarefree x z)
    (sievingProduct_squarefree x z).ne_zero hp
  have hb := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D w hcert
    (lowerRosserWeight_hasLowerLevelSupport _ _)
  apply le_trans _ hb
  have hmass : S.totalMass = ((primes x).card : ℝ) := by simp [S, sieve]
  rw [hmass]
  apply sub_le_sub_left
  calc
    lowerErrSum S D w ≤ ∑ d ∈ sieveDivisors x z D, |residueError x d| := by
      apply sum_le_sum
      intro d hd
      rw [show S.rem d = residueError x d by
        simpa [S] using sieve_rem x z 1 d (by simp)]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one _ _ _)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
      intro d hd
      have hdv := (mem_filter.mp hd).1
      exact supported_mem hx (Nat.pos_of_mem_divisors hdv)
        ((sievingProduct_coprime x z).coprime_dvd_left (Nat.dvd_of_mem_divisors hdv))
        ((by exact_mod_cast (mem_filter.mp hd).2.le : (d : ℝ) ≤ D).trans hD)

private theorem upper_finite {x z q D : ℕ} (hq : q.Prime) (hzq : z < q)
    (hD : 1 < D) (hzD : z < D) :
    let S := sieve x z q
    let w := upperRosserWeight S.prodPrimes D
    S.siftedSum ≤ S.totalMass * S.mainSum w +
          ∑ d ∈ sieveDivisors x z D, |residueError x (q*d)| := by
  intro S w
  have hp (p : ℕ) (hm : p ∈ (sievingProduct x z).primeFactors) : p < D := by
    rw [sievingProduct_factors] at hm
    exact (sieve_prime_mem hm).2.2.1.trans_lt hzD
  have hcert := upperRosserWeight_certificate (sievingProduct_squarefree x z)
    (sievingProduct_squarefree x z).ne_zero hD hp
  refine (siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := S) D hcert).trans ?_
  refine add_le_add le_rfl ?_
  apply sum_le_sum
  intro d hd
  have hqd := sieve_prime_coprime hq hzq (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
  rw [show S.rem d = residueError x (q*d) from sieve_rem x z q d hqd]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one _ _ _)

private theorem upper_errors {x z D : ℕ} (hx : 1 ≤ x) (B : Finset ℕ)
    (hB : ∀ q ∈ B, q.Prime ∧ z < q ∧ q.Coprime x ∧
      (q : ℝ) * D ≤ (x : ℝ) ^ (5 / 8 : ℝ)) :
    (∑ q ∈ B, ∑ d ∈ sieveDivisors x z D, |residueError x (q*d)|) ≤
      ∑ e ∈ supportedModuli x, |residueError x e| := by
  classical
  let pairs := B ×ˢ sieveDivisors x z D
  let modulus := fun t : ℕ × ℕ => t.1 * t.2
  have hinj : Set.InjOn modulus (pairs : Set (ℕ × ℕ)) := by
    intro t ht s hs hEq
    have ht' := mem_product.mp ht
    have hs' := mem_product.mp hs
    have htq := hB _ ht'.1
    have hsq := hB _ hs'.1
    have hdvd : t.1 ∣ s.1 * s.2 := by
      change t.1 * t.2 = s.1 * s.2 at hEq
      rw [← hEq]
      exact dvd_mul_right _ _
    have hc := sieve_prime_coprime htq.1 htq.2.1
      (Nat.dvd_of_mem_divisors (mem_filter.mp hs'.2).1)
    have hd : t.1 ∣ s.1 := (htq.1.dvd_mul.mp hdvd).resolve_right
      (htq.1.coprime_iff_not_dvd.mp hc)
    have hqeq := (Nat.prime_dvd_prime_iff_eq htq.1 hsq.1).mp hd
    apply Prod.ext hqeq
    exact Nat.eq_of_mul_eq_mul_left htq.1.pos (by simpa only [modulus, ← hqeq] using hEq)
  have hsub : pairs.image modulus ⊆ supportedModuli x := by
    intro e he
    obtain ⟨⟨q,d⟩, hm, rfl⟩ := mem_image.mp he
    obtain ⟨hq,hd⟩ := mem_product.mp hm
    obtain ⟨hprime,_,hcop,hpow⟩ := hB q hq
    have hdv := (mem_filter.mp hd).1
    have hdpos := Nat.pos_of_mem_divisors hdv
    have hdcop := (sievingProduct_coprime x z).coprime_dvd_left (Nat.dvd_of_mem_divisors hdv)
    apply supported_mem hx (Nat.mul_pos hprime.pos hdpos) (hcop.mul_left hdcop)
    dsimp [modulus]
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (mem_filter.mp hd).2.le) (Nat.cast_nonneg _)).trans hpow
  rw [← Finset.sum_product (f := fun t => |residueError x (modulus t)|)]
  change (∑ t ∈ pairs, |residueError x (modulus t)|) ≤ _
  rw [← sum_image (f := fun d : ℕ => |residueError x d|) hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _


noncomputable def richertWeight (N q : ℕ) : ℝ :=
  max 0 (1 - 2 * Real.log (q : ℝ) / Real.log (N : ℝ))

theorem richert_nonneg (N q : ℕ) : 0 ≤ richertWeight N q :=
  le_max_left _ _

theorem richert_ge_one {N m : ℕ} (hN : 1 < N) (hm : m ≤ N)
    (hfree : Squarefree m) (hlen : 2 < m.primeFactorsList.length) :
    1 ≤ ∑ q ∈ m.primeFactors, richertWeight N q := by
  have hcard : m.primeFactors.card = m.primeFactorsList.length := by
    rw [Nat.primeFactors, List.toFinset_card_of_nodup hfree.nodup_primeFactorsList]
  have hprod : (∏ q ∈ m.primeFactors, (q : ℝ)) = m := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hfree]
  have hlog : (∑ q ∈ m.primeFactors, Real.log (q : ℝ)) = Real.log (m : ℝ) := by
    rw [← Real.log_prod (fun q hq => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero), hprod]
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfree.ne_zero)
  have hlog_le := Real.log_le_log hm' (by exact_mod_cast hm : (m : ℝ) ≤ N)
  have hlogN := Real.log_pos hN'
  calc
    1 ≤ ((m.primeFactors.card : ℕ) : ℝ) - 2 * Real.log (m : ℝ) / Real.log (N : ℝ) := by
      have hc : (3 : ℝ) ≤ m.primeFactors.card := by
        exact_mod_cast (show 3 ≤ m.primeFactors.card by omega)
      have hl : 2 * Real.log (m : ℝ) / Real.log (N : ℝ) ≤ 2 :=
        (div_le_iff₀ hlogN).mpr (by linarith)
      linarith
    _ = ∑ q ∈ m.primeFactors, (1 - 2 * Real.log (q : ℝ) / Real.log (N : ℝ)) := by
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      rw [← sum_div, ← mul_sum, hlog]
    _ ≤ _ := sum_le_sum (fun _ _ => le_max_right _ _)

theorem richert_zero {N q : ℕ} (hN : 1 < N)
    (hq : (N : ℝ) ^ (1 / 2 : ℝ) < q) : richertWeight N q = 0 := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hl := Real.log_le_log hp hq.le
  rw [Real.log_rpow (by positivity)] at hl
  have hlogN := Real.log_pos hN'
  apply max_eq_left
  have ht : 1 ≤ 2 * Real.log (q : ℝ) / Real.log (N : ℝ) :=
    (le_div_iff₀ hlogN).mpr (by linarith)
  linarith

noncomputable def bandEdge (j : ℕ) : ℝ := 39 / 250 + (43 / 4000) * j

noncomputable def bandMajorant (j : ℕ) : ℝ :=
  2 * (1 - 2 * bandEdge j) * (bandEdge (j + 1) - bandEdge j) /
    (bandEdge j * (5 / 8 - bandEdge (j + 1)))

set_option maxHeartbeats 2000000 in
theorem band_budget : (∑ j ∈ range 32, bandMajorant j) < (29 / 10 : ℝ) := by
  norm_num [bandMajorant, bandEdge, sum_range_succ]

theorem lower_budget : (7 / 2 : ℝ) < 16 / 5 * Real.log 3 := by
  have h := Real.sum_range_le_log_div (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ] at h
  linarith

private noncomputable def bandPrimes (x : ℕ) (l u : ℝ) : Finset ℕ :=
  ((Ioc (cutoff l x) (cutoff u x)).filter Nat.Prime).filter
    (fun q => cutoff (5 / 32) x ≤ q ∧ q.Coprime x)

private noncomputable def primeLogSum (z : ℕ) : ℝ :=
  ∑ q ∈ (Icc 2 z).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ)

private theorem primeLogSum_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℕ => primeLogSum (cutoff a x) / Real.log (x : ℝ)) atTop (𝓝 a) := by
  have ha' := log_cutoff_limit ha
  obtain ⟨_, _, C, hC, _, hM⟩ :=
    Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main
      (inferInstance : DecidablePred Nat.Prime)
  have herr : Tendsto (fun x : ℕ =>
      (primeLogSum (cutoff a x) - Real.log ((cutoff a x : ℕ) : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop log_top :
      Tendsto (fun x : ℕ => C / Real.log (x : ℝ)) atTop (𝓝 0))
    filter_upwards [(cutoff_top ha).eventually_ge_atTop 3, eventually_ge_atTop (2 : ℕ)]
      with x hz hx
    have hlog := Real.log_pos (show (1 : ℝ) < x by exact_mod_cast (show 1 < x by omega))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog]
    apply div_le_div_of_nonneg_right _ hlog.le
    exact (hM (cutoff a x) (by omega)).1
  have hshift : Tendsto (fun x : ℕ =>
      (Real.log ((cutoff a x : ℕ) : ℝ) - Real.log ((cutoff a x - 1 : ℕ) : ℝ)) /
        Real.log (x : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop log_top : Tendsto
        (fun x : ℕ => Real.log 2 / Real.log (x : ℝ)) atTop (𝓝 0))
    · filter_upwards [(cutoff_top ha).eventually_ge_atTop 1] with x hx
      apply div_nonneg _ (Real.log_natCast_nonneg _)
      exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (show 0 < cutoff a x - 1 by omega))
        (by exact_mod_cast Nat.sub_le (cutoff a x) 1))
    · filter_upwards [(cutoff_top ha).eventually_ge_atTop 1] with x hx
      apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg _)
      have hh : (cutoff a x : ℝ) ≤ 2 * ((cutoff a x - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show cutoff a x ≤ 2 * (cutoff a x - 1) by omega)
      have hh := Real.log_le_log (show 0 < (cutoff a x : ℝ) by exact_mod_cast
        (show 0 < cutoff a x by omega)) hh
      rw [Real.log_mul (by norm_num) (by exact_mod_cast
        (show cutoff a x - 1 ≠ 0 by omega))] at hh
      linarith
  have ht := (herr.add hshift).add ha'
  simp only [zero_add] at ht
  apply ht.congr
  intro x
  ring

private theorem prime_band_sum {l u ε : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∑ q ∈ bandPrimes x l u, (1 : ℝ) / ((q : ℝ) - 1) ≤
      (u - l) / l + ε := by
  let r := (u-l)/l
  let δ := ε / (2 * (r+1))
  have hu : 0 < u := hl.trans_le hlu
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hlu) hl.le
  have hδ : 0 < δ := by positivity
  have ht := ((primeLogSum_limit hu).sub (primeLogSum_limit hl)).const_mul ((1 + δ) / l)
  have hlim : ((1 + δ) / l) * (u-l) < r + ε := by
    calc
      _ = r + δ*r := by dsimp [r]; ring
      _ < _ := by
        have h := (div_mul_cancel₀ ε (show 2 * (r+1) ≠ 0 by positivity))
        change δ * (2 * (r+1)) = ε at h
        nlinarith
  have hev := (tendsto_order.1 ht).2 _ hlim
  filter_upwards [hev, (cutoff_top hl).eventually_ge_atTop (⌈1 / δ⌉₊ + 1),
    eventually_ge_atTop (2 : ℕ)] with x hv hz hx
  have hx' : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlog := Real.log_pos hx'
  have hc : cutoff l x ≤ cutoff u x := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hx'.le hlu)
  have hs : (Icc 2 (cutoff l x)).filter Nat.Prime ⊆ (Icc 2 (cutoff u x)).filter Nat.Prime :=
    filter_subset_filter _ (Icc_subset_Icc_right hc)
  have hdiff : (Icc 2 (cutoff u x)).filter Nat.Prime \ (Icc 2 (cutoff l x)).filter Nat.Prime =
      (Ioc (cutoff l x) (cutoff u x)).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
    by_cases hq : q.Prime
    · have := hq.two_le
      simp only [hq, and_true]
      omega
    · simp [hq]
  have hsum := Finset.sum_sdiff hs (f := fun q : ℕ => Real.log (q : ℝ) / (q : ℝ))
  rw [hdiff] at hsum
  change (∑ q ∈ _, _) + primeLogSum (cutoff l x) = primeLogSum (cutoff u x) at hsum
  have hh : (∑ q ∈ (Ioc (cutoff l x) (cutoff u x)).filter Nat.Prime,
        Real.log (q : ℝ) / (q : ℝ)) =
      primeLogSum (cutoff u x) - primeLogSum (cutoff l x) := by linarith
  refine le_trans ?_ hv.le
  change _ ≤ ((1+δ) / l) * (primeLogSum (cutoff u x) / Real.log (x : ℝ) -
    primeLogSum (cutoff l x) / Real.log (x : ℝ))
  rw [← sub_div, ← hh]
  calc
    _ ≤ ∑ q ∈ bandPrimes x l u, (Real.log (q : ℝ) / (q : ℝ)) *
          ((1 + δ) / l / Real.log (x : ℝ)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨⟨⟨hql, _⟩, hqp⟩, _⟩ := mem_filter.mp hq |>.imp_left
        (fun h => (mem_filter.mp h).imp_left mem_Ioc.mp)
      have hq' : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
      have hceil : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hqz : (⌈1 / δ⌉₊ : ℝ) ≤ (q : ℝ) - 1 := by
        have hi : ⌈1 / δ⌉₊ + 1 ≤ q := by omega
        have hi' : (⌈1 / δ⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hi
        linarith
      have hqp' : (q : ℝ) ≤ (1+δ) * ((q : ℝ) - 1) := by
        have h := (div_le_iff₀ hδ).mp (hceil.trans hqz)
        nlinarith
      have hql' : (x : ℝ)^l < (q : ℝ) := Nat.lt_of_floor_lt hql
      have hlq := Real.log_le_log (by positivity : 0 < (x : ℝ)^l) hql'.le
      rw [Real.log_rpow (by positivity)] at hlq
      calc
        _ ≤ (1+δ) / (q : ℝ) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          (by simpa using hqp')
        _ ≤ _ := by
          have hc' : 1 ≤ Real.log (q : ℝ) / (l * Real.log (x : ℝ)) :=
            (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hlq)
          calc
            _ ≤ ((1+δ) / (q : ℝ)) * (Real.log (q : ℝ) / (l * Real.log (x : ℝ))) :=
              le_mul_of_one_le_right (by positivity) hc'
            _ = _ := by ring
    _ ≤ ∑ q ∈ (Ioc (cutoff l x) (cutoff u x)).filter Nat.Prime,
        (Real.log (q : ℝ) / (q : ℝ)) * ((1 + δ) / l / Real.log (x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun q _ _ => mul_nonneg (div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg _))
          (by positivity))
    _ = _ := by rw [← sum_mul]; ring


private theorem primes_card_even {x : ℕ} (hx : 2 < x) (he : 2 ∣ x) :
    ((Icc 2 x).filter Nat.Prime).card = (primes x).card := by
  have hnp : ¬ x.Prime := fun hp => (Nat.not_prime_of_dvd_of_lt he (by norm_num) hx) hp
  congr 1
  ext p
  simp only [primes, mem_filter, mem_Icc, mem_Ico]
  constructor
  · rintro ⟨⟨h2, hx'⟩, hp⟩
    have hne : p ≠ x := fun h => hnp (h ▸ hp)
    exact ⟨⟨h2, lt_of_le_of_ne hx' hne⟩, hp⟩
  · rintro ⟨⟨h2, hx'⟩, hp⟩
    exact ⟨⟨h2, hx'.le⟩, hp⟩

private theorem scaled_main_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => (((Icc 2 x).filter Nat.Prime).card : ℝ) *
      suzukiVProduct (sieve x (cutoff a x - 1) 1) (cutoff a x : ℝ) / scale x)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) / a)) := by
  have ht := prime_count_limit.mul (normDensity_limit ha (fun _ => 1))
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hs := singular_lower x (truncation x) (le_max_left 3 ⌊Real.log (x : ℝ)⌋₊)
  dsimp [scale]
  field_simp [ne_of_gt hx', ne_of_gt hl, show singular x (truncation x) ≠ 0 by linarith]

private theorem cutoff_le {a b : ℝ} (hab : a ≤ b) {x : ℕ} (hx : 1 ≤ x) :
    cutoff a x ≤ cutoff b x :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) hab)

private theorem cutoff_pow_le (a : ℝ) (x k : ℕ) :
    ((cutoff a x ^ k : ℕ) : ℝ) ≤ (x : ℝ) ^ (a * k) := by
  rw [Nat.cast_pow]
  calc
    _ ≤ ((x : ℝ) ^ a) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]

private theorem ceil_pow_root {z k : ℕ} (hk : k ≠ 0) :
    ⌈((z ^ k : ℕ) : ℝ) ^ (1 / (k : ℝ))⌉₊ = z := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg z),
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk), Real.rpow_one, Nat.ceil_natCast]

private theorem lower_event :
    ∀ᶠ x in atTop, 2 ∣ x →
      (7 / 2 : ℝ) * scale x - (∑ d ∈ supportedModuli x, |residueError x d|) ≤
        (sieve x (cutoff (5 / 32) x - 1) 1).siftedSum := by
  let a : ℝ := 5 / 32
  let γ := Real.eulerMascheroniConstant
  let L := Real.exp γ / 2 * Real.log 3
  let L' := Real.exp (-γ) / a
  have hconst : L * L' = 16 / 5 * Real.log 3 := by
    have he : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp [L, L', a]
    calc
      _ = (Real.exp γ * Real.exp (-γ)) * (16 / 5 * Real.log 3) := by ring
      _ = _ := by rw [he, one_mul]
  have hL : 0 < L := by dsimp [L]; positivity
  have hL' : 0 < L' := by dsimp [L', a]; positivity
  let eps := min (L / 2) ((L * L' - 7 / 2) / (2 * L'))
  have heps : 0 < eps := lt_min (by positivity) (div_pos (by rw [hconst]; linarith [lower_budget]) (by positivity))
  have hmargin : (7 / 2 : ℝ) < (L - eps) * L' := by
    have h := min_le_right (L / 2) ((L * L' - 7 / 2) / (2 * L'))
    change eps ≤ _ at h
    have hh := (le_div_iff₀ (show 0 < 2 * L' by positivity)).mp h
    rw [hconst] at hh
    nlinarith [lower_budget, hconst]
  have hlimit := (scaled_main_limit (show 0 < a by norm_num [a])).const_mul (L-eps)
  obtain ⟨K, hK, hlocal⟩ := sieve_local
  obtain ⟨D₀, hmain⟩ := TH8000Amplitude.lower_at_four hK heps
  filter_upwards [(tendsto_order.1 hlimit).1 _ hmargin,
    (cutoff_top (show 0 < a by norm_num [a])).eventually_ge_atTop (max D₀ 3),
    eventually_ge_atTop (4 : ℕ)] with x hmass hz hx he
  let z := cutoff a x
  let D := z ^ 4
  let S := sieve x (z-1) 1
  have hzD : z ≤ D := Nat.le_self_pow (by decide) z
  have hd : D₀ ≤ D := by omega
  have hDpow : (D : ℝ) ≤ (x : ℝ) ^ (5 / 8 : ℝ) := by
    have h := cutoff_pow_le a x 4
    norm_num [a] at h
    simpa only [D, z, a, Nat.cast_pow] using h
  have hs : ⌈((D : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌉₊ = z := by
    simpa [D] using ceil_pow_root (z := z) (k := 4) (by decide)
  have hbound := hmain D hd S (hlocal x (z-1) 1)
  rw [hs] at hbound
  have hbound := hbound (by omega : 2 ≤ z)
  dsimp only at hbound
  have hp (p : ℕ) (hm : p ∈ S.prodPrimes.primeFactors) : p < z := by
    change p ∈ (sievingProduct x (z-1)).primeFactors at hm
    rw [sievingProduct_factors] at hm
    have := (sieve_prime_mem hm).2.2.1
    omega
  have hbridge := mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D
    (z := z) hp
  rw [← hbridge] at hbound
  have hscale := scale_pos (by omega : 1 < x)
  have hcard := primes_card_even (by omega : 2 < x) he
  change (7 / 2 : ℝ) < (L-eps) *
      ((((Icc 2 x).filter Nat.Prime).card : ℝ) * suzukiVProduct S (z : ℝ) / scale x) at hmass
  rw [hcard, ← mul_div_assoc, lt_div_iff₀ hscale] at hmass
  have hf := lower_finite (x := x) (z := z-1) (D := D) (by omega) (by omega) hDpow
  apply le_trans _ hf
  apply sub_le_sub_right
  calc
    _ ≤ ((primes x).card : ℝ) * ((L-eps) * suzukiVProduct S (z : ℝ)) := by
      calc
        _ ≤ (L-eps) * (((primes x).card : ℝ) * suzukiVProduct S (z : ℝ)) := hmass.le
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)


set_option maxHeartbeats 2500000 in
private theorem upper_band_event {l u δ : ℝ} (hl : 0 < l)
    (hlu : l ≤ u) (hu₀ : 5/32 ≤ u) (hu : u ≤ 1/2) (hδ : 0 < δ) :
    ∀ᶠ x in atTop, 2 ∣ x →
      ∑ q ∈ bandPrimes x l u, richertWeight x q *
        (sieve x (cutoff (5 / 32) x - 1) q).siftedSum ≤
      (1 - 2*l) * (2 / (5 / 8-u) + δ) * ((u-l)/l + δ) * scale x +
          ∑ d ∈ supportedModuli x, |residueError x d| := by
  let a := (5 / 8-u)/3
  let γ := Real.eulerMascheroniConstant
  let K₁ := 2 * Real.exp γ / 3
  let V := Real.exp (-γ) / a
  let ε := δ / (2 * V)
  have ha : 0 < a := by dsimp [a]; linarith
  have hau : a ≤ 5 / 32 := by dsimp [a]; linarith
  have hV : 0 < V := by dsimp [V]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcoeff : (K₁+ε) * V < 2 / (5 / 8-u) + δ := by
    have hγ : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have heq : K₁ * V = 2 / (5 / 8-u) := by
      dsimp [K₁,V,a]
      rw [show 2 * Real.exp γ / 3 * (Real.exp (-γ) / ((5 / 8 - u) / 3)) =
        (Real.exp γ * Real.exp (-γ)) * (2 / (5 / 8-u)) by
          field_simp [show (5/8-u : ℝ) ≠ 0 by linarith], hγ, one_mul]
    have heps : ε * V = δ/2 := by dsimp [ε]; field_simp
    linarith only [show (K₁+ε)*V = K₁*V+ε*V by ring, heq, heps, hδ]
  have hlim := (scaled_main_limit ha).const_mul (K₁+ε)
  obtain ⟨K, hK, hlocal⟩ := sieve_local
  obtain ⟨D₀, hmain⟩ := upper_at_three hK hε
  filter_upwards [(tendsto_order.1 hlim).2 _ hcoeff, prime_band_sum hl hlu hδ,
    (cutoff_top ha).eventually_ge_atTop (max D₀ 3), eventually_ge_atTop (4 : ℕ)]
      with x hm hb hz hx he
  let z := cutoff a x
  let z₀ := cutoff (5 / 32) x
  let D := z ^ 3
  let B := bandPrimes x l u
  let L := scale x
  let H := 2 / (5 / 8-u) + δ
  have hL := scale_pos (by omega : 1 < x)
  have hlog := Real.log_pos (show (1 : ℝ) < x by exact_mod_cast (show 1 < x by omega))
  have hzx : z ≤ z₀ := cutoff_le hau (by omega)
  have hzD : z ≤ D := Nat.le_self_pow (by decide) z
  have hD : D₀ ≤ D := by omega
  have hD2 : 1 < D := by omega
  have hv (q : ℕ) (hq : q ∈ B) :
      q.Prime ∧ z₀ ≤ q ∧ q.Coprime x ∧ (x : ℝ)^l < q ∧ (q : ℝ) ≤ (x : ℝ)^u := by
    obtain ⟨hp, hqz, hcop⟩ := mem_filter.mp hq
    obtain ⟨hiq, hqp⟩ := mem_filter.mp hp
    obtain ⟨hql, hqu⟩ := mem_Ioc.mp hiq
    exact ⟨hqp, hqz, hcop, Nat.lt_of_floor_lt hql,
      (by exact_mod_cast hqu : (q : ℝ) ≤ cutoff u x).trans (Nat.floor_le (by positivity))⟩
  have hDpow : (D : ℝ) ≤ (x : ℝ) ^ (5 / 8-u) := by
    have ht := cutoff_pow_le a x 3
    have heq : a * (3 : ℕ) = 5 / 8-u := by dsimp [a]; norm_num
    rw [heq] at ht
    exact ht
  have hs : ⌈((D : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌉₊ = z := by
    simpa [D] using ceil_pow_root (z := z) (k := 3) (by decide)
  have hcard := primes_card_even (by omega : 2 < x) he
  change (K₁+ε) * ((((Icc 2 x).filter Nat.Prime).card : ℝ) *
    suzukiVProduct (sieve x (z-1) 1) (z : ℝ) / L) < H at hm
  rw [hcard, ← mul_div_assoc, div_lt_iff₀ hL] at hm
  have hu' : 0 ≤ 1 - 2*l := by linarith
  have hH : 0 ≤ H := by dsimp [H]; exact add_nonneg (div_nonneg (by norm_num) (by linarith)) hδ.le
  have hrow (q : ℕ) (hq : q ∈ B) :
      richertWeight x q * (sieve x (z₀-1) q).siftedSum ≤
        (1-2*l) * H * L * (1 / ((q : ℝ)-1)) +
          ∑ d ∈ sieveDivisors x (z-1) D, |residueError x (q*d)| := by
    obtain ⟨hqp, hqz, _, hql, _⟩ := hv q hq
    have hq' : (1 : ℝ) < q := by exact_mod_cast hqp.one_lt
    have hlogq := Real.log_le_log (by positivity : 0 < (x : ℝ)^l) hql.le
    rw [Real.log_rpow (by positivity)] at hlogq
    have hw : richertWeight x q ≤ 1-2*l := by
      apply max_le hu'
      have hh : 2*l ≤ 2*Real.log (q : ℝ)/Real.log (x : ℝ) :=
        (le_div_iff₀ hlog).mpr (by nlinarith)
      linarith
    have hw' : richertWeight x q ≤ 1 := hw.trans (by linarith)
    let S := sieve x (z-1) q
    have hp (p : ℕ) (hmp : p ∈ S.prodPrimes.primeFactors) : p < z := by
      change p ∈ (sievingProduct x (z-1)).primeFactors at hmp
      rw [sievingProduct_factors] at hmp
      have := (sieve_prime_mem hmp).2.2.1
      omega
    have hU := hmain D hD S (hlocal x (z-1) q)
    rw [hs] at hU
    have hU := hU (by omega) hp
    have hvEq : suzukiVProduct S (z : ℝ) = suzukiVProduct (sieve x (z-1) 1) (z : ℝ) := rfl
    rw [hvEq] at hU
    have htotal : S.totalMass = ((primes x).card : ℝ) / ((q : ℝ) - 1) := by
      change ((primes x).card : ℝ) / ((q.totient : ℕ) : ℝ) = _
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.one_lt.le, Nat.cast_one]
    have hSmult : S.totalMass * S.mainSum (upperRosserWeight S.prodPrimes D) ≤
        H * L * (1 / ((q : ℝ)-1)) := by
      rw [htotal]
      refine (mul_le_mul_of_nonneg_left hU (by positivity)).trans ?_
      have hinv : 0 ≤ 1 / ((q : ℝ)-1) := by positivity
      convert mul_le_mul_of_nonneg_right hm.le hinv using 1
      ring
    have hprodsub : sievingProduct x (z-1) ∣ sievingProduct x (z₀-1) := by
      unfold sievingProduct sievingPrimes oddPrimes
      exact prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _
        (filter_subset_filter _ (Icc_subset_Icc_right (Nat.sub_le_sub_right hzx 1))))
    have hshift : (sieve x (z₀-1) q).siftedSum ≤ (sieve x (z-1) q).siftedSum := by
      rw [sifted_count, sifted_count]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro p hp'
      obtain ⟨hm, hc⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨hm, hc.coprime_dvd_left hprodsub⟩
    let E := ∑ d ∈ sieveDivisors x (z-1) D, |residueError x (q*d)|
    let M := H * L * (1 / ((q : ℝ)-1))
    have hE : 0 ≤ E := sum_nonneg fun _ _ => abs_nonneg _
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hfinite : S.siftedSum ≤ S.totalMass * S.mainSum (upperRosserWeight S.prodPrimes D) + E :=
      upper_finite (x := x) (z := z-1) hqp (by omega) hD2 (by omega)
    have hh : (sieve x (z₀-1) q).siftedSum ≤ M + E :=
      hshift.trans (hfinite.trans (add_le_add hSmult le_rfl))
    calc
      _ ≤ richertWeight x q * (M + E) := mul_le_mul_of_nonneg_left hh (richert_nonneg _ _)
      _ = richertWeight x q * M + richertWeight x q * E := mul_add _ _ _
      _ ≤ (1-2*l) * M + E := by
        exact add_le_add (mul_le_mul_of_nonneg_right hw hM) (mul_le_of_le_one_left hE hw')
      _ = _ := by dsimp [M,E]; ring
  have hE := upper_errors (x := x) (z := z-1) (D := D) (by omega) B (by
    intro q hq
    obtain ⟨hp, hzq, hc, _, hqpow⟩ := hv q hq
    refine ⟨hp, by omega, hc, ?_⟩
    calc
      _ ≤ (x : ℝ)^u * (x : ℝ)^(5 / 8-u) :=
        mul_le_mul hqpow hDpow (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity), show u + (5 / 8-u) = 5 / 8 by ring])
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  apply add_le_add _ hE
  have hcoef : 0 ≤ (1-2*l) * H * L := by positivity
  convert mul_le_mul_of_nonneg_left hb hcoef using 1
  ring

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ r ∈ Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  by_cases hab : a ≤ b
  · have hle : ∑ r ∈ Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤
        ∑ r ∈ Icc a b, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := sum_le_sum fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ha.trans (mem_Icc.mp hr).1
      rw [show 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) by
        field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) - 1 ≠ 0 by linarith]; ring]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have htele : ∀ k : ℕ, a ≤ k →
        ∑ r ∈ Icc a k, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) = 1 / ((a : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIcc : Icc a (m + 1) = insert (m + 1) (Icc a m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp only [mem_Icc, not_and, not_le]; omega), ih]; push_cast; ring
    rw [htele b hab] at hle
    have hbpos : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Icc_eq_empty hab, sum_empty]; exact one_div_nonneg.mpr (by linarith)

private noncomputable def rough (x z q : ℕ) : Finset ℕ :=
  ((primes x).filter (fun p => q ∣ x-p)).filter
    (fun p => (sievingProduct x z).Coprime (x-p))

private theorem coprime_factor {x p q : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hpn : ¬ p ∣ x) (hqm : q.Prime) (hqd : q ∣ x-p) : q.Coprime x := by
  apply hqm.coprime_iff_not_dvd.mpr
  intro hqx
  have hqp : q ∣ p := by simpa [Nat.sub_sub_self hpx] using Nat.dvd_sub hqx hqd
  exact hpn ((Nat.prime_dvd_prime_iff_eq hqm hp).mp hqp ▸ hqx)

private theorem rough_factor {x z p q : ℕ} (he : 2 ∣ x)
    (hp : p ∈ rough x (z-1) 1) (hpn : ¬p ∣ x)
    (hprime : q.Prime) (hdiv : q ∣ x-p) : z ≤ q ∧ q.Coprime x := by
  have hpm := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hpN := (mem_Ico.mp hpm.1).2
  have hcop := coprime_factor hpm.2 hpN.le hpn hprime hdiv
  refine ⟨?_, hcop⟩
  by_contra! hq
  have hq3 : 3 ≤ q := by
    have := hprime.two_le
    by_contra! hh
    have heq : q = 2 := by omega
    exact hprime.coprime_iff_not_dvd.mp hcop (heq ▸ he)
  have hqm : q ∈ sievingPrimes x (z-1) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq3, by omega⟩, hprime⟩,
      hprime.coprime_iff_not_dvd.mp hcop⟩
  have hqQ : q ∣ sievingProduct x (z-1) := by
    rw [← sievingProduct_factors] at hqm
    exact (Nat.mem_primeFactors.mp hqm).2.1
  have hqcop := (mem_filter.mp hp).2.coprime_dvd_left hqQ
  exact (hprime.coprime_iff_not_dvd.mp hqcop) hdiv

private theorem prime_factor_card_bound {x : ℕ} (hx : 0 < x) :
    (x.primeFactors.card : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
  have hprod : (2 : ℝ)^x.primeFactors.card ≤ x := by
    rw [← prod_const]
    calc
      _ ≤ ∏ q ∈ x.primeFactors, (q : ℝ) :=
        prod_le_prod₀ (fun _ _ => by norm_num)
          (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le)
      _ ≤ _ := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hx x.prod_primeFactors_dvd
  have h := Real.log_le_log (by positivity) hprod
  rw [Real.log_pow] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h

private def squareCandidates (x z : ℕ) : Finset ℕ :=
  (Icc z x).biUnion fun q => (range (x+1)).filter fun m => m ≠ 0 ∧ q^2 ∣ m

private theorem squareCandidates_bound {x z : ℕ} (hz : 2 ≤ z) :
    ((squareCandidates x z).card : ℝ) ≤ (x : ℝ) / ((z : ℝ)-1) := by
  have hc : ((squareCandidates x z).card : ℝ) ≤
      ∑ q ∈ Icc z x, ((x/(q^2) : ℕ) : ℝ) := by
    have hh := card_biUnion_le (s := Icc z x)
      (t := fun q => (range (x+1)).filter fun m => m ≠ 0 ∧ q^2 ∣ m)
    simp_rw [Nat.card_multiples'] at hh
    exact_mod_cast hh
  refine hc.trans ?_
  calc
    _ ≤ ∑ q ∈ Icc z x, (x : ℝ) * (1 / (q : ℝ)^2) := by
      apply sum_le_sum
      intro q _
      have h := (Nat.cast_div_le : ((x / q^2 : ℕ) : ℝ) ≤ (x : ℝ) / ((q^2 : ℕ) : ℝ))
      push_cast at h
      simpa [div_eq_mul_inv] using h
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le z x hz) (Nat.cast_nonneg _)

private theorem biUnion_sum_le (S : Finset ℕ) (T : ℕ → Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ S.biUnion T, f q ≤ ∑ j ∈ S, ∑ q ∈ T j, f q := by
  calc
    _ ≤ ∑ q ∈ S.biUnion T, ∑ j ∈ S, if q ∈ T j then f q else 0 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨j,hj,hjq⟩ := mem_biUnion.mp hq
      simpa only [hjq,ite_true] using
        (single_le_sum (f := fun j => if q ∈ T j then f q else 0)
          (fun i _ => by split <;> first | exact hf q | exact le_rfl) hj)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      have hs : (S.biUnion T).filter (· ∈ T j) = T j := by
        ext q
        exact ⟨fun hq => (mem_filter.mp hq).2,
          fun hq => mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,hq⟩,hq⟩⟩
      rw [hs]

set_option maxHeartbeats 1500000 in
private theorem good_count_bound {x z : ℕ} (_hz : 2 ≤ z) (hx : 2 < x) (he : 2 ∣ x)
    (B : ℕ → Finset ℕ) (n : ℕ)
    (hcover : ∀ q : ℕ, q.Prime → z ≤ q → q.Coprime x →
      (q : ℝ) ≤ (x : ℝ)^(1 / 2 : ℝ) → ∃ j ∈ range n, q ∈ B j) :
    (sieve x (z-1) 1).siftedSum ≤
      (((primes x).filter fun p => (x-p).primeFactorsList.length ≤ 2).card : ℝ) +
      (x.primeFactors.card : ℝ) + (squareCandidates x z).card +
          ∑ j ∈ range n, ∑ q ∈ B j, richertWeight x q * (sieve x (z-1) q).siftedSum := by
  classical
  let good := (primes x).filter fun p => (x-p).primeFactorsList.length ≤ 2
  let rough₁ := rough x (z-1) 1
  let R : ℕ → ℝ := fun p => if p ∈ good then 1 else 0
  let F : ℕ → ℝ := fun p => if p ∈ x.primeFactors then 1 else 0
  let Q : ℕ → ℝ := fun p => if x-p ∈ squareCandidates x z then 1 else 0
  let U : ℕ → ℝ := fun p => ∑ j ∈ range n, ∑ q ∈ B j,
    if q ∣ x-p then richertWeight x q else 0
  have hp (p : ℕ) (hm : p ∈ rough₁) : p ∈ primes x :=
    (mem_filter.mp (mem_filter.mp hm).1).1
  have hm (p : ℕ) (hmp : p ∈ rough₁) : 0 < x-p := by
    have hh := (mem_Ico.mp (mem_filter.mp (hp p hmp)).1).2
    omega
  have hU (p : ℕ) : 0 ≤ U p :=
    sum_nonneg fun _ _ => sum_nonneg fun q _ => by
      split <;> first | exact richert_nonneg x q | exact le_rfl
  have hpoint (p : ℕ) (hmp : p ∈ rough₁) : 1 ≤ R p + F p + Q p + U p := by
    have hpP := (mem_filter.mp (hp p hmp)).2
    by_cases hg : p ∈ good
    · simp only [R, hg, ite_true]
      have hF : 0 ≤ F p := by dsimp [F]; split <;> norm_num
      have hQ : 0 ≤ Q p := by dsimp [Q]; split <;> norm_num
      linarith only [hF, hQ, hU p]
    by_cases hpx : p ∣ x
    · have hf : p ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hpP,hpx,by omega⟩
      simp only [R, hg, ite_false, F, hf, ite_true]
      have hQ : 0 ≤ Q p := by dsimp [Q]; split <;> norm_num
      linarith only [hQ, hU p]
    have hsmall (q : ℕ) (hqp : q.Prime) (hqd : q ∣ x-p) := rough_factor he hmp hpx hqp hqd
    by_cases hfree : Squarefree (x-p)
    · have hlen : 2 < (x-p).primeFactorsList.length := by
        by_contra! hbad
        exact hg (mem_filter.mpr ⟨hp p hmp, hbad⟩)
      have hsum := richert_ge_one (by omega : 1 < x) (Nat.sub_le x p) hfree hlen
      have hfilt : (∑ q ∈ (x-p).primeFactors, richertWeight x q) =
          ∑ q ∈ (x-p).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (x : ℝ)^(1/2:ℝ)),
            richertWeight x q := by
        symm
        apply sum_subset (filter_subset _ _)
        intro q hq hbad
        exact richert_zero (by omega) (lt_of_not_ge (fun h => hbad (mem_filter.mpr ⟨hq,h⟩)))
      rw [hfilt] at hsum
      have hu : (∑ q ∈ (x-p).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (x : ℝ)^(1/2:ℝ)),
          richertWeight x q) ≤ U p := by
        classical
        let qs := (x-p).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (x : ℝ)^(1/2:ℝ))
        let sets := fun j => (B j).filter (fun q => q ∣ x-p)
        have hsub : qs ⊆ (range n).biUnion sets := by
          intro q hq
          obtain ⟨hfact, hbound⟩ := mem_filter.mp hq
          obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hfact
          obtain ⟨j,hj,hjq⟩ := hcover q hqp (hsmall q hqp hqd).1 (hsmall q hqp hqd).2 hbound
          exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hjq,hqd⟩⟩
        calc
          _ ≤ ∑ q ∈ (range n).biUnion sets, richertWeight x q :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => richert_nonneg _ _)
          _ ≤ ∑ j ∈ range n, ∑ q ∈ sets j, richertWeight x q :=
            biUnion_sum_le _ _ _ (richert_nonneg x)
          _ = _ := by simp [U, sets, sum_filter]
      have hF : 0 ≤ F p := by dsimp [F]; split <;> norm_num
      have hQ : 0 ≤ Q p := by dsimp [Q]; split <;> norm_num
      simp only [R, hg, ite_false]
      linarith only [hF, hQ, hsum, hu]
    · rw [Nat.squarefree_iff_prime_squarefree] at hfree
      push Not at hfree
      obtain ⟨q,hqp,hqd⟩ := hfree
      have hqd' := dvd_of_mul_right_dvd hqd
      have hqz := (hsmall q hqp hqd').1
      have hqx := (Nat.le_of_dvd (hm p hmp) hqd').trans (Nat.sub_le x p)
      have hmem : x-p ∈ squareCandidates x z := mem_biUnion.mpr
        ⟨q, mem_Icc.mpr ⟨hqz,hqx⟩, mem_filter.mpr
          ⟨mem_range.mpr (by omega), (hm p hmp).ne', by simpa [pow_two] using hqd⟩⟩
      have hF : 0 ≤ F p := by dsimp [F]; split <;> norm_num
      simp only [R, hg, ite_false, Q, hmem, ite_true]
      linarith only [hF, hU p]
  have hs := sum_le_sum (s := rough₁) (fun p hp => hpoint p hp)
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib] at hs
  have hR : ∑ p ∈ rough₁, R p ≤ (good.card : ℝ) := by
    rw [show (∑ p ∈ rough₁, R p) = ((rough₁.filter (· ∈ good)).card : ℝ) by
      unfold R
      rw [← sum_filter]
      simp]
    exact Nat.cast_le.mpr (card_le_card fun p hp => (mem_filter.mp hp).2)
  have hF : ∑ p ∈ rough₁, F p ≤ (x.primeFactors.card : ℝ) := by
    rw [show (∑ p ∈ rough₁, F p) = ((rough₁.filter (· ∈ x.primeFactors)).card : ℝ) by
      unfold F
      rw [← sum_filter]
      simp]
    exact Nat.cast_le.mpr (card_le_card fun p hp => (mem_filter.mp hp).2)
  have hQ : ∑ p ∈ rough₁, Q p ≤ ((squareCandidates x z).card : ℝ) := by
    rw [show (∑ p ∈ rough₁, Q p) =
      ((rough₁.filter (fun p => x-p ∈ squareCandidates x z)).card : ℝ) by
        unfold Q
        rw [← sum_filter]
        simp]
    apply Nat.cast_le.mpr
    let A := rough₁.filter (fun p => x-p ∈ squareCandidates x z)
    have hi : Set.InjOn (fun p => x-p) (A : Set ℕ) :=
      (prime_reflect_inj x).mono (fun p hm => hp p (mem_filter.mp hm).1)
    have hsub : A.image (fun p => x-p) ⊆ squareCandidates x z := by
      intro m h
      obtain ⟨p,hm,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hm).2
    exact (card_image_of_injOn hi).ge.trans (card_le_card hsub)
  have hUeq : (∑ p ∈ rough₁, U p) =
      ∑ j ∈ range n, ∑ q ∈ B j, richertWeight x q * (sieve x (z-1) q).siftedSum := by
    unfold U
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, sifted_count]
    have heq : (rough₁.filter fun p => q ∣ x-p) = rough x (z-1) q := by
      ext p
      simp [rough₁, rough, and_assoc, and_comm]
    rw [heq]
    rfl
  rw [sifted_count]
  change (rough₁.card : ℝ) ≤ _
  linarith only [hs,hR,hF,hQ,hUeq]

private theorem band_cover :
    ∀ᶠ x : ℕ in atTop, ∀ q : ℕ, q.Prime → cutoff (5/32) x ≤ q → q.Coprime x →
      (q : ℝ) ≤ (x : ℝ)^(1/2:ℝ) →
      ∃ j ∈ range 32, q ∈ bandPrimes x (bandEdge j) (bandEdge (j+1)) := by
  have hsmall : bandEdge 0 < 5/32 := by norm_num [bandEdge]
  have hpos : 0 < bandEdge 0 := by norm_num [bandEdge]
  have hd := ((tendsto_rpow_atTop (sub_pos.mpr hsmall)).comp cast_top).eventually_ge_atTop 2
  have hb := ((tendsto_rpow_atTop hpos).comp cast_top).eventually_ge_atTop 2
  filter_upwards [hd,hb,eventually_ge_atTop (2:ℕ)] with x hdx hbx hx q hqp hqz hcop hqmax
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hh : (x : ℝ)^(bandEdge 0) * 2 ≤ (x : ℝ)^(5/32:ℝ) := by
    calc
      _ ≤ (x : ℝ)^(bandEdge 0) * (x : ℝ)^(5/32-bandEdge 0) :=
        mul_le_mul_of_nonneg_left hdx (by positivity)
      _ = _ := by rw [← Real.rpow_add hx', add_sub_cancel]
  change 2 ≤ (x : ℝ) ^ bandEdge 0 at hbx
  have hgap : cutoff (bandEdge 0) x < cutoff (5/32) x := by
    have h1 : ((cutoff (bandEdge 0) x : ℕ) : ℝ) + 1 ≤ (x : ℝ) ^ (5 / 32 : ℝ) := by
      have h2 : (cutoff (bandEdge 0) x : ℝ) ≤ (x : ℝ)^(bandEdge 0) := Nat.floor_le (by positivity)
      linarith
    exact Nat.le_floor (by exact_mod_cast h1)
  have hlast : q ≤ cutoff (bandEdge 32) x := Nat.le_floor (by
    simpa only [show bandEdge 32 = (1/2:ℝ) by norm_num [bandEdge]] using hqmax)
  have he : ∃ i : ℕ, q ≤ cutoff (bandEdge i) x := ⟨32,hlast⟩
  let i := Nat.find he
  have hi : q ≤ cutoff (bandEdge i) x := Nat.find_spec he
  have hi32 : i ≤ 32 := Nat.find_min' he hlast
  have hi0 : 0 < i := by
    by_contra! hn
    have hz : i = 0 := by omega
    rw [hz] at hi
    omega
  let j := i-1
  have hj : j < 32 := by dsimp [j]; omega
  have heq : j+1 = i := by dsimp [j]; omega
  have hmin : cutoff (bandEdge j) x < q :=
    lt_of_not_ge (Nat.find_min he (by dsimp [j,i]; omega))
  refine ⟨j, mem_range.mpr hj, mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hmin, by simpa only [heq] using hi⟩, hqp⟩, hqz,hcop⟩⟩

private noncomputable def upperCoefficient (δ : ℝ) (j : ℕ) : ℝ :=
  let l := bandEdge j
  let u := bandEdge (j+1)
  (1-2*l) * (2/(5/8-u)+δ) * ((u-l)/l+δ)

set_option maxHeartbeats 2500000 in
private theorem aggregate_upper_event :
    ∀ᶠ x : ℕ in atTop, 2 ∣ x →
      ∑ j ∈ range 32, ∑ q ∈ bandPrimes x (bandEdge j) (bandEdge (j+1)),
        richertWeight x q * (sieve x (cutoff (5/32) x - 1) q).siftedSum ≤
      (29/10:ℝ) * scale x + 32 * ∑ d ∈ supportedModuli x, |residueError x d| := by
  let F := fun δ => ∑ j ∈ range 32, upperCoefficient δ j
  have hcont : Continuous F := by
    unfold F upperCoefficient
    fun_prop
  have hF : F 0 < 29/10 := by
    unfold F
    convert band_budget using 1
    apply sum_congr rfl
    intro j _
    unfold upperCoefficient bandMajorant
    dsimp only
    rw [mul_comm (bandEdge j), ← div_div]
    ring
  have ht : Tendsto F (𝓝 (0 : ℝ)) (𝓝 (F 0)) := hcont.continuousAt
  have hv := (tendsto_order.1 ht).2 _ hF
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hv
  let δ := r/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsum : F δ < 29/10 := hnear (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; dsimp [δ]; linarith)
  have hall : ∀ᶠ x : ℕ in atTop, ∀ j ∈ range 32, 2 ∣ x →
      ∑ q ∈ bandPrimes x (bandEdge j) (bandEdge (j+1)),
        richertWeight x q * (sieve x (cutoff (5/32) x - 1) q).siftedSum ≤
      upperCoefficient δ j * scale x + ∑ d ∈ supportedModuli x, |residueError x d| := by
    refine (eventually_all_finset _).2 ?_
    intro j hj
    have hj' : (j : ℝ) ≤ 31 := by
      exact_mod_cast (show j ≤ 31 by have := mem_range.mp hj; omega)
    have hnon : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    apply upper_band_event _ _ _ _ hδ <;> simp only [bandEdge,Nat.cast_add,Nat.cast_one] <;> linarith
  filter_upwards [hall,eventually_ge_atTop (2:ℕ)] with x hx hx2 he
  refine (sum_le_sum (fun j hj => hx j hj he)).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  have hscale : 0 ≤ scale x := (scale_pos (by omega : 1 < x)).le
  exact add_le_add (mul_le_mul_of_nonneg_right hsum.le hscale) le_rfl

private theorem exceptional_event :
    ∀ᶠ x : ℕ in atTop,
      (x.primeFactors.card : ℝ) + (squareCandidates x (cutoff (5/32) x)).card ≤
        (1/40:ℝ) * scale x := by
  let a : ℝ := 5/32
  let z := cutoff a
  have ha : 0 < a := by norm_num [a]
  have hs1 := ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1))
    |>.tendsto_div_nhds_zero).comp cast_top
  have hs2 := ((isLittleO_log_rpow_rpow_atTop 2 ha)
    |>.tendsto_div_nhds_zero).comp cast_top
  have l1 : ∀ᶠ x : ℕ in atTop, Real.log (x:ℝ)^3 / x <
      (1/80:ℝ) * Real.log 2 := by
    have hh := (tendsto_order.1 hs1).2 _ (show (0:ℝ) < (1/80:ℝ) * Real.log 2 by positivity)
    simpa only [Function.comp_apply, Pi.div_apply, Real.rpow_ofNat, Real.rpow_one] using hh
  have l2 : ∀ᶠ x : ℕ in atTop, Real.log (x:ℝ)^2 / (x:ℝ)^a < (1/160:ℝ) := by
    have hh := (tendsto_order.1 hs2).2 _ (show (0:ℝ)<1/160 by norm_num)
    simpa only [Function.comp_apply, Pi.div_apply, Real.rpow_two] using hh
  filter_upwards [l1,l2,(cutoff_top ha).eventually_ge_atTop 3,
    ((tendsto_rpow_atTop ha).comp cast_top).eventually_ge_atTop 4,
    eventually_ge_atTop (2:ℕ)] with x h1 h2 hz hp hx
  have hxp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl := Real.log_pos (show (1:ℝ)<x by exact_mod_cast (show 1<x by omega))
  have hlog2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hfloor := Nat.lt_floor_add_one ((x : ℝ)^a)
  change 4 ≤ (x : ℝ)^a at hp
  have hz' : (4 : ℝ) ≤ z x := by
    exact_mod_cast (show 4 ≤ cutoff a x by omega)
  have hbr : (x:ℝ)^a / 2 ≤ (z x : ℝ)-1 := by
    change (x:ℝ)^a < (z x : ℝ) + 1 at hfloor
    linarith
  have hbase : (x : ℝ)/Real.log (x:ℝ)^2 ≤ scale x := by
    have hsing := singular_lower x (truncation x) (le_max_left ..)
    dsimp [scale]
    exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hsing hxp.le) (sq_nonneg _)
  have hA := prime_factor_card_bound (x := x) (by omega)
  have hB := squareCandidates_bound (x := x) (z := z x) (by dsimp [z]; omega)
  have hhA : Real.log (x:ℝ)/Real.log 2 ≤ (1/80:ℝ) * ((x:ℝ)/Real.log (x:ℝ)^2) := by
    have hh := (div_lt_iff₀ hxp).mp h1
    rw [mul_div_assoc', div_le_div_iff₀ hlog2 (by positivity)]
    nlinarith only [hh]
  have hhB : (x:ℝ)/((z x:ℝ)-1) ≤ (1/80:ℝ) * ((x:ℝ)/Real.log (x:ℝ)^2) := by
    have hh := (div_lt_iff₀ (by positivity : 0 < (x:ℝ)^a)).mp h2
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith : 0 < (z x:ℝ)-1) (by positivity)]
    have hh' : Real.log (x:ℝ)^2 ≤ (1/80:ℝ) * ((z x:ℝ)-1) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hh' hxp.le]
  have hh := mul_le_mul_of_nonneg_left hbase (show (0:ℝ)≤1/40 by norm_num)
  linarith only [hA,hB,hhA,hhB,hh]

private theorem residue_absorbed (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℕ in atTop,
      33 * (C * (x : ℝ) / Real.log (x : ℝ)^4) ≤ (1/40:ℝ) * scale x := by
  filter_upwards [log_top.eventually_ge_atTop (1+1320*C), eventually_ge_atTop (2:ℕ)]
    with x hlarge hx
  have hl : 0 < Real.log (x : ℝ) := by linarith
  have hSq : 1320*C ≤ Real.log (x : ℝ)^2 := by
    nlinarith [mul_nonneg hl.le (show 0 ≤ Real.log (x:ℝ)-1 by linarith)]
  have hs := singular_lower x (truncation x) (le_max_left ..)
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  dsimp [scale]
  field_simp [hl.ne']
  nlinarith [mul_nonneg (show 0 ≤ singular x (truncation x)-1 by linarith) (sq_nonneg (Real.log (x:ℝ)))]

private theorem classical_ite_eq {α : Type} (p : Prop) [d : Decidable p] (u v : α) :
    @ite α p (Classical.propDecidable p) u v = @ite α p d u v :=
  congrArg (fun i => @ite α p i u v) (Subsingleton.elim _ _)

private theorem classical_filter_eq (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    @Finset.filter ℕ p (fun a => Classical.propDecidable (p a)) s = s.filter p :=
  Finset.filter_congr_decidable s p _

end PascadiChen

open PascadiChen Finset Filter
open scoped Topology Classical

theorem Conjectures.Goldbach.SynthPascadi5over8Chen1plus2ConstantBoost : (letI := Classical.propDecidable;
(∀ (A : ℝ), 0 < A →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (N : ℕ) (lam_s : ℕ → ℝ), 16 ≤ N → 2 ∣ N →
      (∀ d : ℕ, |lam_s d| ≤ 1) →
      (∀ d : ℕ, ((N : ℝ) ^ ((5 : ℝ) / 8)) < (d : ℝ) → lam_s d = 0) →
      |∑ d ∈ Finset.Icc 1 N,
        if Nat.Coprime d N then
          lam_s d * ((((Finset.Ico 2 N).filter
            (fun p : ℕ => Nat.Prime p ∧ d ∣ (N - p))).card : ℝ) -
            (((Finset.Ico 2 N).filter Nat.Prime).card : ℝ) / (Nat.totient d : ℝ))
        else 0| ≤ C * (N : ℝ) / ((Real.log (N : ℝ)) ^ A)) →
∃ (N₀ : ℕ), 16 ≤ N₀ ∧
  ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
    let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
    let sing : ℝ :=
      2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)));
    ((11 : ℝ) / 20) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
      (((Finset.Ico 2 N).filter (fun p : ℕ =>
          Nat.Prime p ∧ (N - p).primeFactorsList.length ≤ 2)).card : ℝ)) := by
  classical
  intro h
  obtain ⟨C,hC,hCbd⟩ := h 4 (by norm_num)
  have hE : ∀ x, 16 ≤ x → 2 ∣ x →
      ∑ d ∈ supportedModuli x, |residueError x d| ≤ C * (x:ℝ) / Real.log (x:ℝ)^4 := by
    intro x hx he
    rw [← Real.rpow_ofNat]
    apply abs_residue_sum C (4:ℝ)
    intro w hw hs
    simpa only [residueError_eq, primes, Real.rpow_ofNat, classical_ite_eq,
      classical_filter_eq] using hCbd x w hx he hw hs
  have hev : ∀ᶠ x : ℕ in atTop, 16 ≤ x ∧ 2 ≤ cutoff (5/32) x ∧
      (2 ∣ x → (11/20:ℝ)*scale x ≤
        ((((primes x).filter (fun p => (x-p).primeFactorsList.length ≤ 2)).card : ℕ) : ℝ)) := by
    filter_upwards [lower_event, aggregate_upper_event, band_cover, exceptional_event,
      residue_absorbed C hC, (cutoff_top (show (0:ℝ)<5/32 by norm_num)).eventually_ge_atTop 3,
      eventually_ge_atTop (16:ℕ)] with x hl hu hc hbad hrem hz hx
    refine ⟨hx, by omega, fun he => ?_⟩
    have hgood := good_count_bound (z := cutoff (5/32) x) (by omega) (by omega) he
      (fun j => bandPrimes x (bandEdge j) (bandEdge (j+1))) 32 hc
    have hr := mul_le_mul_of_nonneg_left (hE x hx he) (show (0:ℝ)≤33 by norm_num)
    linarith only [hl he, hu he, hgood, hbad, hrem, hr]
  obtain ⟨M,hM⟩ := eventually_atTop.mp hev
  refine ⟨max 16 M, le_max_left .., fun x hx he => ?_⟩
  have hb := (hM x ((le_max_right ..).trans hx)).2.2 he
  rw [show (11/20:ℝ) * scale x = (11/20:ℝ) * singular x (truncation x) * (x:ℝ) /
    Real.log (x:ℝ)^2 by unfold scale; ring] at hb
  simpa only [primes, singular, truncation, oddPrimes, twinFactor, divFactor,
    Finset.filter_filter, classical_filter_eq] using hb
