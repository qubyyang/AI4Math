import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev

-- Quantitative Mertens estimate, adapted from ChenProgressionsNThirtieth.MertensCore
-- (Goldbach repository, verified contribution by zhenzhudingzhen528-cpu).
namespace SmoothTriplesMertens

open Filter MeasureTheory Topology
open scoped BigOperators

/-! ### 1. Mertens First and Second Theorems -/

/-- Sum of `log p / p` over primes `p ≤ x`. -/
noncomputable def primeLogDivSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Sum of `1 / p` over primes `p ≤ x`. -/
noncomputable def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private lemma card_Icc_filter_dvd {n d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have hbij : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = (Finset.Icc 1 (n / d)).card := by
    refine (Finset.card_bij (fun m _ => d * m) ?_ ?_ ?_).symm
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmd⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · exact (Nat.mul_le_mul_left d hmd).trans (Nat.mul_div_le n d)
    · intro m₁ _ m₂ _ h
      exact mul_left_cancel₀ (by omega : d ≠ 0) h
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkI, m, rfl⟩
      rcases Finset.mem_Icc.mp hkI with ⟨h1, hle⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at h1
      have hmd : m ≤ n / d :=
        (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by simpa [mul_comm] using hle)
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmd⟩, rfl⟩
  rw [hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel (n / d) 1

private lemma sum_log_Icc_eq_sum_vonMangoldt_mul_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
  calc ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)
      = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact (ArithmeticFunction.vonMangoldt_sum (n := k)).symm
    _ = ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n,
          if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdk, hk0⟩
          have hd0 : d ≠ 0 := fun h0 => by subst h0; simp at hdk; exact hk0 hdk
          exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, (Nat.le_of_dvd (by omega) hdk).trans hkn⟩, hdk⟩
        · rintro ⟨_, hdk⟩
          exact ⟨hdk, by omega⟩
    _ = ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_Icc_filter_dvd (Finset.mem_Icc.mp hd).1]

private lemma integral_log_one_to_nat {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in (1 : ℝ)..(n : ℝ), Real.log t = (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (n : ℝ),
      HasDerivAt (fun x : ℝ => x * Real.log x - x) (Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le h1n] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x - x) (1 * Real.log t + t * t⁻¹ - 1) t :=
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id' t)
    convert h1 using 1
    field_simp [ht0]
    ring
  have hint : IntervalIntegrable Real.log volume (1 : ℝ) (n : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h1n]
    exact Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Real.log_one, mul_zero, zero_sub, sub_neg_eq_add] at hftc
  linarith

private lemma sum_log_Icc_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ∧
      ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  constructor
  · rw [← integral_log_one_to_nat hn]
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hhi : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hi1 : IntervalIntegrable Real.log volume (1 : ℝ) (m : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hm1]
        exact Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]
      have hi2 : IntervalIntegrable Real.log volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hhi]
        exact Real.continuousOn_log.mono fun t ht => by show t ≠ 0; linarith [ht.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hstep : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
        calc ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log t
            ≤ ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), Real.log ((m + 1 : ℕ) : ℝ) := by
              refine intervalIntegral.integral_mono_on hhi hi2 intervalIntegrable_const ?_
              intro t ht
              exact Real.log_le_log (by linarith [ht.1]) ht.2
          _ = (((m + 1 : ℕ) : ℝ) - (m : ℝ)) * Real.log ((m + 1 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ = Real.log ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      linarith
  · calc ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 n, Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
          exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkn)
      _ = (n : ℝ) * Real.log (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : n + 1 - 1 = n := by omega
          rw [this]

private lemma sum_vonMangoldt_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 1 ≤ ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) ∧
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        Real.log (n : ℝ) + (Real.log 4 + 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have heq := sum_log_Icc_eq_sum_vonMangoldt_mul_div n
  have hlog := sum_log_Icc_bounds hn
  have hpsi_eq : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d = Chebyshev.psi (n : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hpsi_le : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d ≤
      (Real.log 4 + 4) * (n : ℝ) := by
    rw [hpsi_eq]
    exact Chebyshev.psi_le_const_mul_self hn_pos.le
  have hupper : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) ≤
      (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdiv_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n d)
    have h1 := mul_le_mul_of_nonneg_left hdiv_le (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    calc ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ)
        ≤ ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ)) := h1
      _ = (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) := by ring
  have hlower : (n : ℝ) * (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d ≤
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hlt : n < d * (n / d + 1) := Nat.lt_mul_div_succ n (by omega)
    have hltR : (n : ℝ) < (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv_ge : (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : ℕ) : ℝ) := by
      have : (n : ℝ) / (d : ℝ) < ((n / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr (by linarith)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hdiv_ge (ArithmeticFunction.vonMangoldt_nonneg (n := d))
    calc (n : ℝ) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) - ArithmeticFunction.vonMangoldt d
        = ArithmeticFunction.vonMangoldt d * ((n : ℝ) / (d : ℝ) - 1) := by ring
      _ ≤ ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) := h1
  constructor
  · have hA : (n : ℝ) * (Real.log (n : ℝ) - 1) ≤
        (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hA hn_pos
  · have hB : (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) + (Real.log 4 + 4)) := by
      linarith
    exact le_of_mul_le_mul_left hB hn_pos

private lemma sum_Icc_two_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, r ^ k ≤ r ^ 2 / (1 - r) := by
  have h1mr : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1mr]
  have hmul : (∑ k ∈ Finset.Icc 2 K, r ^ k) * (1 - r) =
      ∑ k ∈ Finset.Icc 2 K, (r ^ k - r ^ (k + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hmul]
  rcases lt_or_ge K 2 with hK | hK
  · have hemp : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have htele : ∀ m : ℕ, 2 ≤ m →
        ∑ k ∈ Finset.Icc 2 m, (r ^ k - r ^ (k + 1)) = r ^ 2 - r ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hIcc : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : j + 1 ∉ Finset.Icc 2 j := by simp
        rw [hIcc, Finset.sum_insert hnot, ih]
        ring
    rw [htele K hK]
    have hnn : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
    linarith

private noncomputable def ppTailConst : ℝ :=
  4 * ∑' m : ℕ, (m : ℝ) ^ (-(3 / 2 : ℝ))

private lemma primePower_tail_bound (n : ℕ) :
    0 ≤ (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
          primeLogDivSum (n : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
          primeLogDivSum (n : ℝ) ≤ ppTailConst := by
  have hprime_sum : primeLogDivSum (n : ℝ) =
      ∑ d ∈ (Finset.Icc 1 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    unfold primeLogDivSum
    rw [Nat.floor_natCast]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hp1, hp2⟩; exact ⟨⟨hp2.one_le, by omega⟩, hp2⟩
      · rintro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
    · rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have hdiff_eq : (∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      primeLogDivSum (n : ℝ) =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime),
        ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
    rw [hprime_sum]
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime
      (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ))
    linarith
  constructor
  · rw [hdiff_eq]
    exact Finset.sum_nonneg fun d _ =>
      div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := d)) (Nat.cast_nonneg d)
  · rcases lt_or_ge n 2 with hn2 | hn2
    · have hemp : (Finset.Icc 1 n).filter (fun d => ¬ d.Prime) ⊆ {1} := by
        intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd; simp; omega
      have hzero : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime),
          ArithmeticFunction.vonMangoldt d / (d : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd1 : d = 1 := Finset.mem_singleton.mp (hemp hd)
        subst hd1
        simp
      rw [hdiff_eq, hzero]
      unfold ppTailConst
      exact mul_nonneg (by norm_num) (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    · have hIoc : Finset.Icc 1 n = Finset.Ioc 0 ⌊(n : ℝ)⌋₊ := by
        rw [Nat.floor_natCast]; ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      have htot : ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d / (d : ℝ) =
          ∑ d ∈ (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter IsPrimePow,
            ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
        rw [hIoc, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hp : IsPrimePow d
        · simp [hp]
        · simp [hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]
      rw [htot, Chebyshev.sum_PrimePow_eq_sum_sum
        (fun d => ArithmeticFunction.vonMangoldt d / (d : ℝ)) (Nat.cast_nonneg n)]
      set K : ℕ := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
      have hK1 : 1 ≤ K := by
        refine Nat.le_floor ?_
        have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        push_cast
        rw [one_le_div (Real.log_pos one_lt_two)]
        exact Real.log_le_log (by norm_num) hn2R
      have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1not : 1 ∉ Finset.Icc 2 K := by simp
      rw [hsplit, Finset.sum_insert h1not]
      have hk1 : ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (1 : ℕ))⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt (p ^ 1) / ((p ^ 1 : ℕ) : ℝ) = primeLogDivSum (n : ℝ) := by
        simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one, Nat.floor_natCast]
        rw [hprime_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩,
          fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩⟩
      rw [hk1, add_sub_cancel_left]
      have hstep1 : ∑ k ∈ Finset.Icc 2 K,
          ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 K,
            ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hsub : (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime ⊆
            (Finset.Icc 1 n).filter Nat.Prime := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpI, hpp⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, ?_⟩, hpp⟩
          have hple : p ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ := (Finset.mem_Ioc.mp hpI).2
          have h1 : (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 := by
              rw [div_le_one (by exact_mod_cast (by omega : 0 < k))]; exact_mod_cast (by omega : 1 ≤ k)
            calc (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn1 hexp
              _ = (n : ℝ) := Real.rpow_one _
          have hfl : ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ≤ n := by
            have hfm : ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono h1
            rwa [Nat.floor_natCast] at hfm
          exact hple.trans hfl
        calc ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
              ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ)
            = ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime,
              Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpp : p.Prime := (Finset.mem_filter.mp hp).2
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                ArithmeticFunction.vonMangoldt_apply_prime hpp]
              push_cast
              rw [one_div, inv_pow, div_eq_mul_inv]
          _ ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
              Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
                  (by positivity)
      refine hstep1.trans ?_
      rw [Finset.sum_comm]
      have hstep2 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 2 K, Real.log (p : ℝ) * ((1 / (p : ℝ)) ^ k) ≤
          ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, 4 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        rw [← Finset.mul_sum]
        have hgeom : ∑ k ∈ Finset.Icc 2 K, (1 / (p : ℝ)) ^ k ≤
            (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) :=
          sum_Icc_two_geom_le (by positivity) (by rw [div_lt_one hp_pos]; linarith) K
        have hsimp : (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp
        have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
          have hsq : (p : ℝ) = (Real.sqrt (p : ℝ)) ^ 2 := (Real.sq_sqrt hp_pos.le).symm
          have h1 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
            conv_lhs => rw [hsq]
            rw [Real.log_pow]
            ring
          have h2 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) := by
            have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
            linarith
          linarith
        have hmul1 : Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 K, (1 / (p : ℝ)) ^ k ≤
            (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          exact mul_le_mul hlog_le (hgeom.trans_eq hsimp) (by positivity) (by positivity)
        refine hmul1.trans ?_
        have hp1_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hden : (p : ℝ) * ((p : ℝ) / 2) ≤ (p : ℝ) * ((p : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hp1_ge hp_pos.le
        have hfrac : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
          have h1 : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) * ((p : ℝ) / 2)) :=
            one_div_le_one_div_of_le (by positivity) hden
          have h2 : 1 / ((p : ℝ) * ((p : ℝ) / 2)) = 2 / (p : ℝ) ^ 2 := by
            field_simp [hp_pos.ne']
          linarith
        have h3 : (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            (2 * Real.sqrt (p : ℝ)) * (2 / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        refine h3.trans_eq ?_
        rw [Real.sqrt_eq_rpow, show (p : ℝ) ^ (2 : ℕ) = (p : ℝ) ^ (2 : ℝ) by norm_cast]
        rw [show (2 * (p : ℝ) ^ (1 / 2 : ℝ)) * (2 / (p : ℝ) ^ (2 : ℝ)) =
          4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ (2 : ℝ)) by ring]
        rw [← Real.rpow_sub hp_pos]
        norm_num
      refine hstep2.trans ?_
      rw [← Finset.mul_sum]
      unfold ppTailConst
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hsumm : Summable (fun m : ℕ => (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      exact hsumm.sum_le_tsum _ fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _

private noncomputable def mertensFirstConst : ℝ := Real.log 4 + 5 + ppTailConst

private lemma mertensFirstConst_pos : 0 < mertensFirstConst := by
  unfold mertensFirstConst ppTailConst
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hts : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _
  linarith

/-- Mertens first theorem: `|∑_{p ≤ x} log p / p - log x| ≤ C₁` for all `x ≥ 1`. -/
theorem mertens_first {x : ℝ} (hx : 1 ≤ x) :
    |primeLogDivSum x - Real.log x| ≤ mertensFirstConst := by
  set n : ℕ := Nat.floor x
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsum_eq : primeLogDivSum x = primeLogDivSum (n : ℝ) := by
    unfold primeLogDivSum
    rw [Nat.floor_natCast]
  rw [hsum_eq]
  rcases sum_vonMangoldt_div_bounds hn1 with ⟨hvm1, hvm2⟩
  rcases primePower_tail_bound n with ⟨hpp1, hpp2⟩
  have hlog_ge : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le
  have hlog_diff : Real.log x - Real.log (n : ℝ) ≤ 1 := by
    rw [← Real.log_div (by linarith) hn_pos.ne']
    have hdiv : x / (n : ℝ) ≤ 1 + 1 / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : (1 + 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) + 1 := by field_simp [hn_pos.ne']
      linarith
    have h1 : Real.log (x / (n : ℝ)) ≤ x / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) hn_pos)
    have h2 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast hn1
    linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hpp_nn : 0 ≤ ppTailConst := by
    unfold ppTailConst
    exact mul_nonneg (by norm_num) (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _)
  rw [abs_le]
  unfold mertensFirstConst
  constructor <;> linarith

private lemma integrableOn_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.Ioi a) := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := ((Real.hasDerivAt_log ht0).inv hlog0).neg
    convert hd using 1
    field_simp [ht0, hlog0]
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ (t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    positivity
  have hlim : Tendsto (fun u : ℝ => -(Real.log u)⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_log_atTop.inv_tendsto_atTop).neg
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim

private lemma integral_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    ∫ t in Set.Ioi a, (t * (Real.log t) ^ 2)⁻¹ = (Real.log a)⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := ((Real.hasDerivAt_log ht0).inv hlog0).neg
    convert hd using 1
    field_simp [ht0, hlog0]
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ (t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    positivity
  have hlim : Tendsto (fun u : ℝ => -(Real.log u)⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_log_atTop.inv_tendsto_atTop).neg
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim

private lemma measurable_primeLogDivSum : Measurable primeLogDivSum := by
  have hfn : Measurable (fun n : ℕ =>
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) :=
    measurable_of_countable _
  exact hfn.comp Nat.measurable_floor

private lemma measurable_primeRecipSum : Measurable primeRecipSum := by
  have hfn : Measurable (fun n : ℕ =>
      ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :=
    measurable_of_countable _
  exact hfn.comp Nat.measurable_floor

private lemma integrableOn_mertensFirstRem {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2))
      (Set.Ioi a) := by
  have hdom := (integrableOn_Ioi_inv_mul_log_sq (by linarith : 1 < a)).const_mul mertensFirstConst
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) :=
      (measurable_primeLogDivSum.sub Real.measurable_log).div
        (measurable_id.mul (Real.measurable_log.pow_const 2))
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
    have ht0 : 0 < t := by linarith
    have hden_pos : 0 < t * (Real.log t) ^ 2 :=
      mul_pos ht0 (sq_pos_of_pos (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mertens_first ht1) (inv_nonneg.mpr hden_pos.le)

/-- Explicit Meissel-Mertens constant via Abel summation of `primeLogDivSum`. -/
noncomputable def mertensM : ℝ :=
  1 - Real.log (Real.log 2) +
    ∫ t in Set.Ioi (2 : ℝ), (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)

/-- Explicit Mertens second theorem error constant. -/
noncomputable def mertensC : ℝ := 2 * mertensFirstConst

lemma mertensC_pos : 0 < mertensC := by
  unfold mertensC
  linarith [mertensFirstConst_pos]

private lemma primeRecipSum_abel {x : ℝ} (_hx : 2 ≤ x) :
    primeRecipSum x =
      primeLogDivSum x / Real.log x +
        ∫ t in Set.Ioc (2 : ℝ) x, primeLogDivSum t / (t * (Real.log t) ^ 2) := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = primeLogDivSum t := by
    intro t
    unfold primeLogDivSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => rfl
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k = primeRecipSum x := by
    unfold primeRecipSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => ?_
    · ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    · dsimp only [c]
      split_ifs with hp
      · have hlog0 : Real.log (k : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
        field_simp [hlog0]
      · simp
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ => (Real.log u)⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (Real.differentiableAt_log ht0).inv hlog0
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) x,
      deriv (fun u : ℝ => (Real.log u)⁻¹) t = -(t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd : HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
      (Real.hasDerivAt_log ht0).inv hlog0
    rw [hd.deriv]
    field_simp [ht0, hlog0]
  have hint : IntegrableOn (deriv (fun u : ℝ => (Real.log u)⁻¹)) (Set.Icc (2 : ℝ) x) := by
    have hcont : ContinuousOn (fun t : ℝ => -(t * (Real.log t) ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden0 : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlog0)
      exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden0).neg.continuousWithinAt
    refine MeasureTheory.IntegrableOn.congr_fun hcont.integrableOn_Icc
      (fun t ht => (hderiv_eq t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hdiff hint
  rw [hlhs, hsum_c x] at habel
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) x,
      deriv (fun u : ℝ => (Real.log u)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc (2 : ℝ) x, primeLogDivSum t / (t * (Real.log t) ^ 2) := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hderiv_eq t ⟨ht.1.le, ht.2⟩, hsum_c t]
    ring
  rw [hint_eq] at habel
  rw [div_eq_mul_inv, mul_comm (primeLogDivSum x)]
  linarith

/-- Explicit Mertens second theorem for `primeRecipSum x` (`∑_{p ≤ x} 1/p`). -/
theorem mertens_reciprocal_sum_explicit {x : ℝ} (hx : 2 ≤ x) :
    |primeRecipSum x - (Real.log (Real.log x) + mertensM)| ≤ mertensC / Real.log x := by
  have habel := primeRecipSum_abel hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_int : ∫ t in Set.Ioc (2 : ℝ) x, Real.log t / (t * (Real.log t) ^ 2) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (Real.log t / (t * (Real.log t) ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hd : HasDerivAt (fun u : ℝ => Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)
      convert hd using 1
      field_simp [ht0, hlogt]
    have hint : IntervalIntegrable (fun t : ℝ => Real.log t / (t * (Real.log t) ^ 2)) volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx]
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden0 : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlogt)
      exact ((Real.continuousAt_log ht0).div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden0).continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_rem_2 : IntegrableOn
      (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) (Set.Ioi 2) :=
    integrableOn_mertensFirstRem le_rfl
  have hint_rem_ioc : IntegrableOn
      (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) (Set.Ioc 2 x) :=
    hint_rem_2.mono_set Set.Ioc_subset_Ioi_self
  have hint_rem_x : IntegrableOn
      (fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) (Set.Ioi x) :=
    integrableOn_mertensFirstRem hx
  have hint_log_ioc : IntegrableOn
      (fun t : ℝ => Real.log t / (t * (Real.log t) ^ 2)) (Set.Ioc 2 x) := by
    have hcont : ContinuousOn (fun t : ℝ => Real.log t / (t * (Real.log t) ^ 2)) (Set.Icc 2 x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden0 : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hlogt)
      exact ((Real.continuousAt_log ht0).div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden0).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsplit_fun : ∫ t in Set.Ioc (2 : ℝ) x, primeLogDivSum t / (t * (Real.log t) ^ 2) =
      (∫ t in Set.Ioc (2 : ℝ) x, Real.log t / (t * (Real.log t) ^ 2)) +
      (∫ t in Set.Ioc (2 : ℝ) x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) := by
    rw [← MeasureTheory.integral_add hint_log_ioc hint_rem_ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  have hsplit_dom : ∫ t in Set.Ioi (2 : ℝ),
      (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2) =
      (∫ t in Set.Ioc (2 : ℝ) x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) +
      (∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)) := by
    have hu : Set.Ioc (2 : ℝ) x ∪ Set.Ioi x = Set.Ioi 2 := Set.Ioc_union_Ioi_eq_Ioi hx
    rw [← hu]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_rem_ioc hint_rem_x
  have hdiff : primeRecipSum x - (Real.log (Real.log x) + mertensM) =
      (primeLogDivSum x - Real.log x) / Real.log x -
        ∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2) := by
    have h1 : primeLogDivSum x / Real.log x = 1 + (primeLogDivSum x - Real.log x) / Real.log x := by
      field_simp [hlogx.ne']
      ring
    unfold mertensM
    linarith
  rw [hdiff]
  have hbd1 : |(primeLogDivSum x - Real.log x) / Real.log x| ≤ mertensFirstConst / Real.log x := by
    rw [abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (mertens_first (by linarith)) hlogx.le
  have hbd2 : |∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| ≤
      mertensFirstConst / Real.log x := by
    have h1 := MeasureTheory.abs_integral_le_integral_abs
      (f := fun t : ℝ => (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2))
      (μ := volume.restrict (Set.Ioi x))
    have h2 : ∫ t in Set.Ioi x, |(primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| ≤
        ∫ t in Set.Ioi x, mertensFirstConst * (t * (Real.log t) ^ 2)⁻¹ := by
      refine MeasureTheory.setIntegral_mono_on hint_rem_x.abs
        ((integrableOn_Ioi_inv_mul_log_sq (by linarith : 1 < x)).const_mul mertensFirstConst)
        measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
      have hden_pos : 0 < t * (Real.log t) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])))
      rw [abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mertens_first ht1) (inv_nonneg.mpr hden_pos.le)
    rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_log_sq (by linarith : 1 < x),
      ← div_eq_mul_inv] at h2
    exact h1.trans h2
  have htri : |(primeLogDivSum x - Real.log x) / Real.log x -
      ∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| ≤
      |(primeLogDivSum x - Real.log x) / Real.log x| +
      |∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le ((primeLogDivSum x - Real.log x) / Real.log x)
        (-(∫ t in Set.Ioi x, (primeLogDivSum t - Real.log t) / (t * (Real.log t) ^ 2)))
  have hCsplit : mertensC / Real.log x =
      mertensFirstConst / Real.log x + mertensFirstConst / Real.log x := by
    unfold mertensC; ring
  linarith

/-- Required Theorem 1: Mertens second theorem for `∑_{p ≤ x} 1/p`. -/
theorem mertens_reciprocal_sum :
    ∃ M C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime, (1 : ℝ) / p -
          (Real.log (Real.log x) + M)| ≤ C / Real.log x :=
  ⟨mertensM, mertensC, mertensC_pos, fun _ hx => mertens_reciprocal_sum_explicit hx⟩

end SmoothTriplesMertens

namespace SmoothTriplesCofactorProof

open Finset Filter
open scoped BigOperators Topology

noncomputable section

private def smallPrimes (t : ℝ) : Finset ℕ :=
  (Icc 2 ⌊Real.exp t⌋₊).filter Nat.Prime

private def rows (x : ℝ) : Finset ℕ :=
  (Icc 2 (⌊x⌋₊ - 1)).filter (fun p : ℕ => p.Prime ∧ x < ((p ^ 2 : ℕ) : ℝ))

private def divisor (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private theorem divisor_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < divisor s :=
  Finset.prod_pos fun p hp => (hs p hp).pos

private theorem divisor_dvd {s : Finset ℕ} {q : ℕ} (hq : q ≠ 0)
    (hs : ∀ p ∈ s, Nat.Prime p) : divisor s ∣ q ↔ s ⊆ q.primeFactors := by
  have h : (divisor s).primeFactors = s := Nat.primeFactors_prod hs
  have hh := Nat.prod_primeFactors_dvd_iff (n := divisor s) hq
  rw [h] at hh
  exact hh

-- Expand over subsets of the small primes, then count the multiples of each product.
private theorem expandRow (z : Finset ℕ) (hz : ∀ p ∈ z, Nat.Prime p) (v : ℂ) (n : ℕ) :
    (∑ q ∈ Icc 1 n, v ^ (z.filter (fun p => p ∈ q.primeFactors)).card) =
      ∑ s ∈ z.powerset, (v - 1) ^ s.card * ((n / divisor s : ℕ) : ℂ) := by
  classical
  let a : Finset ℕ → ℂ := fun s => (v - 1) ^ s.card
  have he : ∀ q ∈ Icc 1 n,
      v ^ (z.filter (fun p => p ∈ q.primeFactors)).card =
        ∑ s ∈ z.powerset, if divisor s ∣ q then a s else 0 := by
    intro q hq
    have hq0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hq).1
    have hset : (z.powerset.filter fun s => divisor s ∣ q) =
        (z.filter fun p => p ∈ q.primeFactors).powerset := by
      ext s
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hs, hd⟩ p hp
        exact mem_filter.mpr ⟨hs hp, (divisor_dvd hq0 (fun l hl => hz l (hs hl))).mp hd hp⟩
      · intro hs
        have hs' : s ⊆ z := fun p hp => (mem_filter.mp (hs hp)).1
        exact ⟨hs', (divisor_dvd hq0 (fun l hl => hz l (hs' hl))).mpr
          (fun p hp => (mem_filter.mp (hs hp)).2)⟩
    rw [← sum_filter, hset, ← show (1 : ℂ) + (v - 1) = v by ring, ← prod_const,
      prod_one_add]
    simp only [a, prod_const]
  calc
    _ = ∑ q ∈ Icc 1 n, ∑ s ∈ z.powerset, if divisor s ∣ q then a s else 0 :=
      sum_congr rfl he
    _ = ∑ s ∈ z.powerset, a s * ((n / divisor s : ℕ) : ℂ) := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
        SmoothTriplesMertens.card_Icc_filter_dvd
          (divisor_pos (fun p hp => hz p (mem_powerset.mp hs hp)))]

private theorem smallPrimes_factors (t : ℝ) (q : ℕ) :
    (smallPrimes t).filter (fun p => p ∈ q.primeFactors) =
      q.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp t) := by
  ext p
  simp only [smallPrimes, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, hp⟩, _⟩, hq⟩
    exact ⟨hq, (Nat.cast_le.mpr hp).trans (Nat.floor_le (Real.exp_pos t).le)⟩
  · rintro ⟨hq, hp⟩
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hq
    exact ⟨⟨⟨hprime.two_le, Nat.le_floor hp⟩, hprime⟩, hq⟩

private def rowMass (x : ℝ) (d : ℕ) : ℝ :=
  (∑ p ∈ rows x, (↑((⌊x⌋₊ - 1) / (p * d)) : ℝ)) / x

private theorem expandDifference (x t : ℝ) (v : ℂ) :
    (∑ p ∈ rows x, ∑ q ∈ Icc 1 ((⌊x⌋₊ - 1) / p),
      v ^ (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp t)).card) / (x : ℂ) -
      (Real.log 2 : ℂ) * ∏ p ∈ smallPrimes t, (1 + (v - 1) / (p : ℂ)) =
    ∑ s ∈ (smallPrimes t).powerset,
      (v - 1) ^ s.card * ((rowMass x (divisor s) - Real.log 2 / divisor s : ℝ) : ℂ) := by
  classical
  simp_rw [← smallPrimes_factors, expandRow (smallPrimes t) (fun p hp => (mem_filter.mp hp).2),
    Nat.div_div_eq_div_mul]
  rw [sum_comm, sum_div, prod_one_add, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [rowMass, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, ← mul_sum, prod_div_distrib, prod_const]
  unfold divisor
  push_cast
  ring


private def primesThrough (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊ + 1)).filter Nat.Prime

private def primeBand (a y : ℝ) : Finset ℕ :=
  primesThrough y \ primesThrough a

private theorem mem_primesThrough {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primesThrough x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp [primesThrough, Nat.le_floor_iff hx, and_comm]

private theorem mem_primeBand {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) {p : ℕ} :
    p ∈ primeBand a y ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [primeBand, Finset.mem_sdiff, mem_primesThrough ha, mem_primesThrough hy]
  constructor
  · rintro ⟨⟨hp, hpy⟩, hn⟩
    exact ⟨hp, lt_of_not_ge (fun h => hn ⟨hp, h⟩), hpy⟩
  · rintro ⟨hp, hap, hpy⟩
    exact ⟨⟨hp, hpy⟩, fun h => (not_le_of_gt hap) h.2⟩

private def bandMass (a y : ℝ) : ℝ :=
  ∑ p ∈ primeBand a y, (1 : ℝ) / p

private theorem band_error {M C a y : ℝ}
    (hm : ∀ x : ℝ, 2 ≤ x →
      |SmoothTriplesMertens.primeRecipSum x - (Real.log (Real.log x) + M)| ≤
        C / Real.log x)
    (ha : 2 ≤ a) (hay : a ≤ y) :
    |bandMass a y - (Real.log (Real.log y) - Real.log (Real.log a))| ≤
      C / Real.log y + C / Real.log a := by
  have hsub : primesThrough a ⊆ primesThrough y := fun p hp => by
    obtain ⟨h1, h2⟩ := (mem_primesThrough (by linarith : 0 ≤ a)).mp hp
    exact (mem_primesThrough (by linarith : 0 ≤ y)).mpr ⟨h1, h2.trans hay⟩
  have he : bandMass a y =
      SmoothTriplesMertens.primeRecipSum y - SmoothTriplesMertens.primeRecipSum a := by
    exact eq_sub_of_add_eq (sum_sdiff hsub)
  rw [he, show SmoothTriplesMertens.primeRecipSum y - SmoothTriplesMertens.primeRecipSum a -
      (Real.log (Real.log y) - Real.log (Real.log a)) =
      (SmoothTriplesMertens.primeRecipSum y - (Real.log (Real.log y) + M)) -
      (SmoothTriplesMertens.primeRecipSum a - (Real.log (Real.log a) + M)) by ring]
  exact (abs_sub _ _).trans (add_le_add (hm y (ha.trans hay)) (hm a ha))

private theorem divfloor_error {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 0 < k) :
    (↑((⌊x⌋₊ - 1) / k) : ℝ) ≤ x / (k : ℝ) ∧
      x / (k : ℝ) - 3 ≤ (↑((⌊x⌋₊ - 1) / k) : ℝ) := by
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : ((⌊x⌋₊ - 1 : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by linarith))
  have hN' : x < ((⌊x⌋₊ - 1 : ℕ) : ℝ) + 2 := by
    rw [Nat.cast_sub hfloor, Nat.cast_one]
    linarith [Nat.lt_floor_add_one x]
  set n := ⌊x⌋₊ - 1
  constructor
  · apply (le_div_iff₀ hk').2
    have hcast : ((n / k : ℕ) : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n k
    exact hcast.trans hN
  · have hquot : n < (n / k + 1) * k :=
      (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
    have hquot' : (n : ℝ) < ((↑(n / k) : ℝ) + 1) * (k : ℝ) := by
      exact_mod_cast hquot
    rw [sub_le_iff_le_add, div_le_iff₀ hk']
    nlinarith only [hN', hquot', hk1]

private theorem rows_sandwich {x a y : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a)
    (hy : 0 ≤ y) (hasq : a ^ 2 = x) (hyx : y + 2 ≤ x) {d : ℕ} (hd : 0 < d) :
    rowMass x d ≤ bandMass a x / d ∧
      bandMass a y / d - 3 * y / x ≤ rowMass x d ∧ 0 ≤ rowMass x d := by
  have hx0 : 0 < x := by linarith
  have hsq {p : ℕ} : a < (p : ℝ) ↔ x < ((p ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, ← hasq]
    exact (pow_lt_pow_iff_left₀ ha (Nat.cast_nonneg p) (by decide : 2 ≠ 0)).symm
  have hlarge : rows x ⊆ primeBand a x := by
    intro p hp
    obtain ⟨⟨_, hpx⟩, hprime, hs⟩ := mem_filter.mp hp
      |>.imp_left mem_Icc.mp
    exact (mem_primeBand ha hx0.le).mpr ⟨hprime, hsq.mpr hs,
      (Nat.cast_le.mpr (hpx.trans (Nat.sub_le _ _))).trans (Nat.floor_le hx0.le)⟩
  have hsmall : primeBand a y ⊆ rows x := by
    intro p hp
    obtain ⟨hprime, hap, hpy⟩ := (mem_primeBand ha hy).mp hp
    have hfloor : p + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le, by omega⟩, hprime, hsq.mp hap⟩
  let f : ℕ → ℝ := fun p => (↑((⌊x⌋₊ - 1) / (p * d)) : ℝ) / x
  let g : ℕ → ℝ := fun p => (1 : ℝ) / p / d
  have hrow : rowMass x d = ∑ p ∈ rows x, f p := by simp [rowMass, f, sum_div]
  have hband (z : ℝ) : bandMass a z / d = ∑ p ∈ primeBand a z, g p := by
    simp [bandMass, g, sum_div]
  have hpoint {p : ℕ} (hp : p.Prime) : f p ≤ g p ∧ g p - 3 / x ≤ f p := by
    have hk : 0 < p * d := Nat.mul_pos hp.pos hd
    have h := divfloor_error hx hk
    have he : g p = (x / ((p * d : ℕ) : ℝ)) / x := by
      simp only [g, Nat.cast_mul]
      field_simp [hx0.ne']
    rw [he, ← sub_div]
    exact ⟨div_le_div_of_nonneg_right h.1 hx0.le, div_le_div_of_nonneg_right h.2 hx0.le⟩
  have hcard : ((primeBand a y).card : ℝ) ≤ y := by
    have hsubset : primeBand a y ⊆ Icc 1 ⌊y⌋₊ := fun p hp => by
      obtain ⟨hprime, _, hpy⟩ := (mem_primeBand ha hy).mp hp
      exact mem_Icc.mpr ⟨hprime.one_le, Nat.le_floor hpy⟩
    have hc := card_le_card hsubset
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hy)
  rw [hrow, hband x, hband y]
  refine ⟨?_, ?_, sum_nonneg fun p _ => div_nonneg (Nat.cast_nonneg _) hx0.le⟩
  · exact (sum_le_sum fun p hp =>
      (hpoint ((mem_primeBand ha hx0.le).mp (hlarge hp)).1).1).trans
      (sum_le_sum_of_subset_of_nonneg hlarge fun p _ _ => by dsimp [g]; positivity)
  · calc
      _ ≤ (∑ p ∈ primeBand a y, g p) - ((primeBand a y).card : ℝ) * (3 / x) := by
        have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 3 / x)
        linarith [show 3 * y / x = y * (3 / x) by ring]
      _ = ∑ p ∈ primeBand a y, (g p - 3 / x) := by
        simp [sum_sub_distrib, nsmul_eq_mul]
      _ ≤ ∑ p ∈ primeBand a y, f p :=
        sum_le_sum fun p hp => (hpoint ((mem_primeBand ha hy).mp hp).1).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsmall fun p _ _ =>
        div_nonneg (Nat.cast_nonneg _) hx0.le


-- An interior prime band leaves room for the floor errors on short divisors.
private theorem computable_row_error {M C b : ℝ} (hC : 0 < C) (hb : 4 ≤ b)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |SmoothTriplesMertens.primeRecipSum x - (Real.log (Real.log x) + M)| ≤
        C / Real.log x) :
    ∀ d : ℕ, 0 < d →
      |rowMass (Real.exp (b ^ 2)) d - Real.log 2 / d| ≤ (4 * C + 8) / d ∧
      ((d : ℝ) ≤ Real.exp (b / 2) →
        |rowMass (Real.exp (b ^ 2)) d - Real.log 2 / d| ≤ (4 * C + 8) / b / d) := by
  intro d hd
  let l : ℝ := b ^ 2
  let x := Real.exp l
  let a := Real.exp (l / 2)
  let y := Real.exp (l - b)
  have hb0 : 0 < b := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlb : 2 * b ≤ l := by dsimp [l]; nlinarith
  have hhalf : l / 2 ≤ l - b := by linarith
  have hhalf0 : 0 < l / 2 := by linarith
  have hx1 : 1 ≤ x := Real.one_le_exp (by linarith)
  have ha2 : 2 ≤ a := (by linarith : 2 ≤ l / 2 + 1).trans (Real.add_one_le_exp _)
  have hay : a ≤ y := Real.exp_le_exp.mpr hhalf
  have hax : a ≤ x := Real.exp_le_exp.mpr (by linarith)
  have haxsq : a ^ 2 = x := by
    dsimp [a, x]
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hyx : y + 2 ≤ x := by
    have he : x = y * Real.exp b := by
      dsimp [x,y]
      rw [← Real.exp_add, sub_add_cancel]
    have hy2 := ha2.trans hay
    have hbexp : 2 ≤ Real.exp b := (by linarith : 2 ≤ b + 1).trans (Real.add_one_le_exp _)
    rw [he]
    nlinarith
  obtain ⟨hupper, hlower, hnonneg⟩ :=
    rows_sandwich hx1 (Real.exp_pos _).le (Real.exp_pos _).le haxsq hyx hd
  have he₁ := band_error hm ha2 hax
  have he₂ := band_error hm ha2 hay
  change |bandMass a x - (Real.log (Real.log (Real.exp l)) -
    Real.log (Real.log (Real.exp (l / 2))))| ≤
      C / Real.log (Real.exp l) + C / Real.log (Real.exp (l / 2)) at he₁
  change |bandMass a y - (Real.log (Real.log (Real.exp (l - b))) -
    Real.log (Real.log (Real.exp (l / 2))))| ≤
      C / Real.log (Real.exp (l - b)) + C / Real.log (Real.exp (l / 2)) at he₂
  simp only [Real.log_exp] at he₁ he₂
  have hlog : Real.log l - Real.log (l / 2) = Real.log 2 := by
    rw [← Real.log_div (by linarith : l ≠ 0) (by linarith : l / 2 ≠ 0)]
    congr 1
    field_simp [show l ≠ 0 by linarith]
  rw [hlog] at he₁
  have hc (z : ℝ) (hz : b ≤ z) : C / z ≤ C / b :=
    div_le_div_of_nonneg_left hC.le hb0 hz
  have h1 : bandMass a x ≤ Real.log 2 + 2 * C / b := by
    have he := (abs_le.mp he₁).2.trans (add_le_add (hc l (by linarith)) (hc (l / 2) (by linarith)))
    rw [← add_div] at he
    rw [← two_mul] at he
    linarith only [he]
  have hratio : Real.log l - Real.log (l - b) ≤ 2 / b := by
    rw [← Real.log_div (by linarith : l ≠ 0) (by linarith : l - b ≠ 0)]
    have hden : 0 < l - b := by linarith
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hden)).trans ?_
    rw [sub_le_iff_le_add]
    rw [div_le_iff₀ hden]
    have he : (2 / b + 1) * (l - b) = l + b - 2 := by
      dsimp [l]
      field_simp
      ring
    rw [he]
    linarith
  have h2 : Real.log 2 - (2 * C + 2) / b ≤ bandMass a y := by
    have he := (neg_le_neg (add_le_add (hc (l - b) (by linarith))
      (hc (l / 2) (by linarith)))).trans (abs_le.mp he₂).1
    rw [← add_div] at he
    have hsum : (2 * C + 2) / b = (C + C) / b + 2 / b := by ring
    linarith only [he, hratio, hlog, hsum]
  have hydiv : 3 * y / x = 3 * Real.exp (-b) := by
    dsimp [x, y]
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    ring
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc0 : 0 ≤ C / b := by positivity
  have hc1 : C / b ≤ C := by
    rw [div_le_iff₀ hb0]
    nlinarith
  constructor
  · apply abs_le.mpr
    constructor
    · rw [le_sub_iff_add_le]
      have he : -( (4 * C + 8) / (d : ℝ)) + Real.log 2 / d ≤ 0 := by
        rw [← neg_div, ← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le
      exact he.trans hnonneg
    · apply sub_le_iff_le_add.mpr
      calc
        _ ≤ bandMass a x / d := hupper
        _ ≤ (Real.log 2 + 2 * C / b) / d := div_le_div_of_nonneg_right h1 hd0.le
        _ ≤ _ := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ hd0.le
          have he : 2 * C / b = 2 * (C / b) := by ring
          linarith only [hc1, he, hC]
  · intro hsmall
    have hround : 3 * y / x ≤ (6 / b) / d := by
      rw [hydiv, le_div_iff₀ hd0]
      calc
        3 * Real.exp (-b) * (d : ℝ) ≤ 3 * Real.exp (-b) * Real.exp (b / 2) :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = 3 * Real.exp (-(b / 2)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ 6 / b := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hb0]
          linarith [Real.add_one_le_exp (b / 2)]
    apply abs_le.mpr
    constructor
    · have hlow := div_le_div_of_nonneg_right h2 hd0.le
      linarith only [hlower, hlow, hround,
        show (Real.log 2 - (2 * C + 2) / b) / (d : ℝ) =
          Real.log 2 / d - ((2 * C + 2) / b) / d by ring,
        show 0 ≤ ((2 * C) / b) / (d : ℝ) by positivity,
        show ((4 * C + 8) / b) / (d : ℝ) =
          ((2 * C + 2) / b) / d + (6 / b) / d + ((2 * C) / b) / d by ring]
    · apply sub_le_iff_le_add.mpr
      calc
        _ ≤ bandMass a x / d := hupper
        _ ≤ (Real.log 2 + 2 * C / b) / d := div_le_div_of_nonneg_right h1 hd0.le
        _ ≤ _ := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ hd0.le
          have he := div_le_div_of_nonneg_right (show 2 * C ≤ 4 * C + 8 by linarith) hb0.le
          linarith only [he]


private def weight (s : Finset ℕ) : ℝ := 2 ^ s.card / divisor s

private theorem sum_weights_prod (z : Finset ℕ) (f : ℕ → ℝ) :
    (∑ s ∈ z.powerset, 2 ^ s.card / ∏ p ∈ s, f p) =
      ∏ p ∈ z, (1 + 2 / f p) := by
  rw [prod_one_add]
  simp_rw [prod_div_distrib, prod_const]

private theorem prod_one_add_le_exp (z : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ z, 0 ≤ f p) :
    (∏ p ∈ z, (1 + f p)) ≤ Real.exp (∑ p ∈ z, f p) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun p hp => by linarith [hf p hp])
    (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp (f p))

private theorem weights_bound {M C t : ℝ} (ht : 1 ≤ t)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |SmoothTriplesMertens.primeRecipSum x - (Real.log (Real.log x) + M)| ≤
        C / Real.log x) (hC : 0 < C) :
    (∑ s ∈ (smallPrimes t).powerset, weight s) ≤
      Real.exp (2 * (|M| + C)) * Real.exp (2 * t) := by
  have h2 : 2 ≤ Real.exp t := (by linarith : 2 ≤ t + 1).trans (Real.add_one_le_exp _)
  have hset : smallPrimes t = primesThrough (Real.exp t) := by
    ext p
    simp only [smallPrimes, primesThrough, mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩
  have he := (abs_le.mp (hm (Real.exp t) h2)).2
  rw [Real.log_exp] at he
  have hsum : ∑ p ∈ smallPrimes t, (1 : ℝ) / p ≤ t + |M| + C := by
    rw [hset]
    change SmoothTriplesMertens.primeRecipSum (Real.exp t) ≤ _
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
    have hdiv : C / t ≤ C := (div_le_iff₀ (by linarith : 0 < t)).2 (by nlinarith)
    linarith [le_abs_self M]
  simp only [weight, divisor, Nat.cast_prod]
  rw [sum_weights_prod, ← Real.exp_add]
  apply (prod_one_add_le_exp _ _ (by intro p hp; positivity)).trans
  apply Real.exp_le_exp.mpr
  simp_rw [show ∀ p : ℕ, (2 : ℝ) / p = 2 * (1 / p) by intro p; ring, ← mul_sum]
  linarith

-- A Rankin bound with exponent one half turns the tail into a second Euler product.
private theorem tail_bound {b t : ℝ} (hb : 0 < b) (ht : 2 * Real.exp t ≤ b / 8) :
    (∑ s ∈ (smallPrimes t).powerset.filter
      (fun s => ¬ (divisor s : ℝ) ≤ Real.exp (b / 2)), weight s) ≤ 8 / b := by
  let z := smallPrimes t
  let w : Finset ℕ → ℝ := fun s => 2 ^ s.card / Real.sqrt (divisor s)
  have hsum : ∑ s ∈ z.powerset, w s ≤ Real.exp (2 * Real.exp t) := by
    have hw : ∀ s : Finset ℕ,
        w s = 2 ^ s.card / ∏ p ∈ s, Real.sqrt (p : ℝ) := by
      intro s
      simp only [w, divisor, Nat.cast_prod]
      rw [Real.sqrt_prod s (fun p _ => Nat.cast_nonneg p)]
    simp_rw [hw]
    rw [sum_weights_prod]
    apply (prod_one_add_le_exp z _ (by intro p hp; positivity)).trans
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ∑ _p ∈ z, (2 : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hp1 : (1 : ℝ) ≤ p := by
          exact_mod_cast (mem_filter.mp hp).2.one_le
        have hs : 1 ≤ Real.sqrt (p : ℝ) := by
          simpa using Real.sqrt_le_sqrt hp1
        exact (div_le_iff₀ (by linarith)).2 (by linarith)
      _ = 2 * (z.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hs : z ⊆ Icc 1 ⌊Real.exp t⌋₊ := fun p hp =>
          mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
        have hc := card_le_card hs
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
        exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
  change (∑ s ∈ z.powerset.filter (fun s => ¬ (divisor s : ℝ) ≤ Real.exp (b / 2)),
    weight s) ≤ _
  calc
    _ ≤ ∑ s ∈ z.powerset.filter (fun s => ¬ (divisor s : ℝ) ≤ Real.exp (b / 2)),
          Real.exp (-(b / 4)) * w s := by
      refine sum_le_sum fun s hs => ?_
      have hsd : Real.exp (b / 2) ≤ (divisor s : ℝ) :=
        (lt_of_not_ge (mem_filter.mp hs).2).le
      have hsd0 : (0 : ℝ) < divisor s := (Real.exp_pos _).trans_le hsd
      have hsqrt : Real.exp (b / 4) ≤ Real.sqrt (divisor s) := by
        have he' : Real.exp (b / 4) ^ 2 = Real.exp (b / 2) := by
          rw [pow_two, ← Real.exp_add]
          ring_nf
        rw [← he'] at hsd
        rwa [← Real.sq_sqrt hsd0.le,
          pow_le_pow_iff_left₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)
            (by decide : 2 ≠ 0)] at hsd
      have hspos : 0 < Real.sqrt (divisor s : ℝ) := Real.sqrt_pos.2 hsd0
      have he : (divisor s : ℝ) = Real.sqrt (divisor s : ℝ) * Real.sqrt (divisor s : ℝ) := by
        rw [← pow_two, Real.sq_sqrt hsd0.le]
      calc
        weight s = w s / Real.sqrt (divisor s : ℝ) := by
          unfold weight w
          rw [div_div, ← he]
        _ ≤ w s / Real.exp (b / 4) :=
          div_le_div_of_nonneg_left (by dsimp [w]; positivity) (Real.exp_pos _) hsqrt
        _ = Real.exp (-(b / 4)) * w s := by rw [Real.exp_neg, div_eq_mul_inv, mul_comm]
    _ ≤ Real.exp (-(b / 4)) * (∑ s ∈ z.powerset, w s) := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intro s h₁ h₂; dsimp [w]; positivity)
    _ ≤ Real.exp (-(b / 8)) := by
      refine (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ 8 / b := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hb]
      linarith [Real.add_one_le_exp (b / 8)]


private theorem cofactor_bound {M C b t : ℝ} (hC : 0 < C) (hb : 4 ≤ b)
    (ht : 1 ≤ t) (hsmall : 2 * Real.exp t ≤ b / 8)
    (hm : ∀ x : ℝ, 2 ≤ x →
      |SmoothTriplesMertens.primeRecipSum x - (Real.log (Real.log x) + M)| ≤
        C / Real.log x) (v : ℂ) (hv : ‖v - 1‖ ≤ 2) :
    ‖(∑ p ∈ rows (Real.exp (b ^ 2)), ∑ q ∈ Icc 1 ((⌊Real.exp (b ^ 2)⌋₊ - 1) / p),
      v ^ (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp t)).card) /
        (Real.exp (b ^ 2) : ℂ) -
      (Real.log 2 : ℂ) * ∏ p ∈ smallPrimes t, (1 + (v - 1) / (p : ℂ))‖ ≤
      (4 * C + 8) * (Real.exp (2 * (|M| + C)) + 8) *
        (Real.exp (2 * t) / b) := by
  classical
  rw [expandDifference]
  let z := (smallPrimes t).powerset
  let e : Finset ℕ → ℝ := fun s => |rowMass (Real.exp (b ^ 2)) (divisor s) -
    Real.log 2 / divisor s|
  let P : Finset ℕ → Prop := fun s => (divisor s : ℝ) ≤ Real.exp (b / 2)
  let K : ℝ := 4 * C + 8
  let H : ℝ := Real.exp (2 * (|M| + C))
  have hb0 : 0 < b := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hds : ∀ s ∈ z, 0 < divisor s := by
    intro s hs
    exact divisor_pos fun p hp => (mem_filter.mp (mem_powerset.mp hs hp)).2
  have hpw (s : Finset ℕ) : ‖v - 1‖ ^ s.card ≤ (2 : ℝ) ^ s.card :=
    pow_le_pow_left₀ (norm_nonneg _) hv _
  have hshort : (∑ s ∈ z.filter P, ‖v - 1‖ ^ s.card * e s) ≤
      (K / b) * (H * Real.exp (2 * t)) := by
    calc
      _ ≤ ∑ s ∈ z.filter P, (K / b) * weight s := by
        refine sum_le_sum fun s hs => ?_
        have hs' := mem_filter.mp hs
        have h := (computable_row_error hC hb hm _ (hds s hs'.1)).2 hs'.2
        calc
          _ ≤ (2 : ℝ) ^ s.card * ((K / b) / divisor s) :=
            mul_le_mul (hpw s) h (abs_nonneg _) (by positivity)
          _ = _ := by unfold weight; ring
      _ ≤ ∑ s ∈ z, (K / b) * weight s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intro s _ _; unfold weight; positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (weights_bound ht hm hC) (by positivity)
  have hlong : (∑ s ∈ z.filter (fun s => ¬ P s), ‖v - 1‖ ^ s.card * e s) ≤
      K * (8 / b) := by
    calc
      _ ≤ ∑ s ∈ z.filter (fun s => ¬ P s), K * weight s := by
        refine sum_le_sum fun s hs => ?_
        have h := (computable_row_error hC hb hm _ (hds s (mem_filter.mp hs).1)).1
        calc
          _ ≤ (2 : ℝ) ^ s.card * (K / divisor s) :=
            mul_le_mul (hpw s) h (abs_nonneg _) (by positivity)
          _ = _ := by unfold weight; ring
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (tail_bound hb0 hsmall) hK
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  change (∑ s ∈ z, ‖v - 1‖ ^ s.card * e s) ≤ K * (H + 8) * (Real.exp (2 * t) / b)
  rw [← sum_filter_add_sum_filter_not z P]
  apply (add_le_add hshort hlong).trans
  have hExp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hExp
    (show 0 ≤ K * (8 / b) by positivity)
  linarith only [hmul,
    show K / b * (H * Real.exp (2 * t)) + K * (8 / b) * Real.exp (2 * t) =
      K * (H + 8) * (Real.exp (2 * t) / b) by ring]

end

end SmoothTriplesCofactorProof

open SmoothTriplesCofactorProof
open Filter
open scoped BigOperators Topology

theorem Conjectures.Erdos.SmoothTriplesCofactorEulerProduct : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let P := fun X : ℝ => (Finset.Icc 2 (N X)).filter
      (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let R := fun X : ℝ => Real.log (Real.log X)
    let T := fun X : ℝ => R X / (20 * Real.log (R X))
    let ω := fun (X : ℝ) (q : ℕ) =>
      (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card
    let ZP := fun X : ℝ => (Finset.Icc 2 ⌊Real.exp (T X)⌋₊).filter Nat.Prime
    let G := fun (X : ℝ) (v : ℂ) =>
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X / p), v ^ (ω X q)) / (X : ℂ)
    let U := fun (X : ℝ) (v : ℂ) =>
      ((Real.log 2 : ℝ) : ℂ) * ∏ l ∈ ZP X, (1 + (v - 1) / (l : ℂ))
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      ∀ v : ℂ, ‖v - 1‖ ≤ (2 : ℝ) → ‖G X v - U X v‖ ≤ C / (T X) ^ 10) := by
  classical
  obtain ⟨M, C, hC, hm⟩ := SmoothTriplesMertens.mertens_reciprocal_sum
  let K : ℝ := (4 * C + 8) * (Real.exp (2 * (|M| + C)) + 8)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  let R : ℝ → ℝ := fun x => Real.log (Real.log x)
  have hR : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog : ∀ᶠ r : ℝ in atTop, Real.log r ≤ (1 / 20 : ℝ) * r := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 20),
      eventually_ge_atTop (0 : ℝ)] with r h hr
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hr] using (le_abs_self (Real.log r)).trans h
  have hgrowth : ∀ᶠ r : ℝ in atTop, r ^ (10 : ℕ) ≤ Real.exp ((2 / 5 : ℝ) * r) := by
    have he : ∀ᶠ r : ℝ in atTop, ‖r ^ (10 : ℕ)‖ ≤ (1 : ℝ) * ‖Real.exp ((2 / 5 : ℝ) * r)‖ :=
      (isLittleO_pow_exp_pos_mul_atTop 10 (by norm_num : (0 : ℝ) < 2 / 5)).bound zero_lt_one
    filter_upwards [he, eventually_ge_atTop (0 : ℝ)] with r h hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _),
      abs_of_nonneg (Real.exp_pos _).le, one_mul] using h
  filter_upwards [hR.eventually (eventually_ge_atTop (100 : ℝ)),
    hR.eventually (eventually_ge_atTop (Real.exp 1)), hR.eventually hlog,
    hR.eventually hgrowth, eventually_gt_atTop (Real.exp 1)] with x hr hre hlogx hg hx
  intro v hv
  let r := R x
  let b := Real.exp (r / 2)
  let t := r / (20 * Real.log r)
  have hr0 : 0 < r := by linarith
  have hlog1 : 1 ≤ Real.log r := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hre
  have hden : 0 < 20 * Real.log r := by linarith
  have ht1 : 1 ≤ t := by
    exact (le_div_iff₀ hden).mpr (by linarith)
  have ht_upper : t ≤ r / 20 := by
    apply div_le_div_of_nonneg_left hr0.le (by norm_num)
    linarith
  have hb : 4 ≤ b := by
    change 4 ≤ Real.exp (r / 2)
    linarith [Real.add_one_le_exp (r / 2)]
  have hb0 : 0 < b := Real.exp_pos _
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  have hlog0 : 0 < Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx.le
    rw [Real.log_exp] at this
    linarith
  have hbx : Real.exp (b ^ 2) = x := by
    dsimp [b, r, R]
    rw [pow_two, ← Real.exp_add, add_halves, Real.exp_log hlog0, Real.exp_log hx0]
  have hexp : Real.exp (r / 10) / b = Real.exp (-((2 / 5 : ℝ) * r)) := by
    dsimp [b]
    rw [← Real.exp_sub]
    congr 1
    ring
  have h16 : Real.exp (r / 10) / b ≤ 1 / 16 := by
    rw [hexp, Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith [Real.add_one_le_exp ((2 / 5 : ℝ) * r)])
  have hsmall : 2 * Real.exp t ≤ b / 8 := by
    have he := Real.exp_le_exp.mpr (show t ≤ r / 10 by linarith)
    have h := (div_le_iff₀ hb0).1 h16
    linarith
  have hbound := cofactor_bound hC hb ht1 hsmall hm v hv
  rw [hbx] at hbound
  refine hbound.trans ?_
  change K * (Real.exp (2 * t) / b) ≤ K / t ^ 10
  have he : Real.exp (2 * t) / b ≤ 1 / t ^ 10 := by
    calc
      _ ≤ Real.exp (r / 10) / b :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hb0.le
      _ = Real.exp (-((2 / 5 : ℝ) * r)) := hexp
      _ ≤ 1 / t ^ 10 := by
        rw [Real.exp_neg, inv_eq_one_div]
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        exact (pow_le_pow_left₀ (by linarith : 0 ≤ t) (by linarith : t ≤ r) 10).trans hg
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he hK.le
