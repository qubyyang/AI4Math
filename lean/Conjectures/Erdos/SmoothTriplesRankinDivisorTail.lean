import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SmoothTriplesRankinDivisorTailProof

private lemma prime_pow_div_dvd_factorial (N p : ℕ) (hp : Nat.Prime p) :
    p ^ (N / p) ∣ N.factorial := by
  have hcard : ((Finset.Icc 1 N).filter (fun m => p ∣ m)).card = N / p := by
    have hEq : (Finset.Icc 1 N).filter (fun m => p ∣ m) =
        (Finset.Icc 1 (N / p)).image (fun k => p * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hmN)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
        · have : 1 ≤ p := hp.one_lt.le
          nlinarith
        · have := (Nat.le_div_iff_mul_le hp.pos).mp hkdiv
          linarith
    rw [hEq, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero), Nat.card_Icc]
    exact Nat.add_sub_cancel (N / p) 1
  have hpow_dvd : p ^ ((Finset.Icc 1 N).filter (fun m => p ∣ m)).card ∣
      ∏ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m), m := by
    have haux : ∀ s : Finset ℕ, (∀ m ∈ s, p ∣ m) → p ^ s.card ∣ ∏ m ∈ s, m := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t hat ih =>
        intro hdiv
        rw [Finset.card_insert_of_notMem hat, pow_succ', Finset.prod_insert hat]
        exact mul_dvd_mul (hdiv a (Finset.mem_insert_self a t))
          (ih fun m hm => hdiv m (Finset.mem_insert_of_mem hm))
    exact haux _ fun m hm => (Finset.mem_filter.mp hm).2
  have hsub_dvd : (∏ m ∈ (Finset.Icc 1 N).filter (fun m => p ∣ m), m) ∣
      ∏ m ∈ Finset.Icc 1 N, m :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  have hfac : ∏ m ∈ Finset.Icc 1 N, m = N.factorial := by
    clear hcard hpow_dvd hsub_dvd
    induction N with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ]
  rw [← hcard, ← hfac]
  exact hpow_dvd.trans hsub_dvd

private lemma prod_prime_pow_dvd_factorial (N : ℕ) :
    (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p)) ∣ N.factorial := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      (∏ p ∈ s, p ^ (N / p)) ∣ N.factorial := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p t hpt ih =>
      intro hpr
      rw [Finset.prod_insert hpt]
      have hp : Nat.Prime p := hpr p (Finset.mem_insert_self p t)
      have h1 : p ^ (N / p) ∣ N.factorial := prime_pow_div_dvd_factorial N p hp
      have h2 : (∏ q ∈ t, q ^ (N / q)) ∣ N.factorial :=
        ih fun q hq => hpr q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ (N / p)) (∏ q ∈ t, q ^ (N / q)) := by
        have hcop_aux : ∀ s' : Finset ℕ, (∀ q ∈ s', Nat.Prime q ∧ p ≠ q) →
            Nat.Coprime (p ^ (N / p)) (∏ q ∈ s', q ^ (N / q)) := by
          intro s'
          induction s' using Finset.induction_on with
          | empty => intro _; simp
          | insert q u hqu ihs =>
            intro hqu'
            rw [Finset.prod_insert hqu]
            obtain ⟨hq, hne⟩ := hqu' q (Finset.mem_insert_self q u)
            have hcpq : Nat.Coprime (p ^ (N / p)) (q ^ (N / q)) :=
              ((Nat.coprime_primes hp hq).mpr hne).pow _ _
            exact hcpq.mul_right (ihs fun r hr => hqu' r (Finset.mem_insert_of_mem hr))
        exact hcop_aux t fun q hq =>
          ⟨hpr q (Finset.mem_insert_of_mem hq), fun h => hpt (h ▸ hq)⟩
      exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  exact haux _ fun p hp => (Finset.mem_filter.mp hp).2

private lemma sum_log_primes_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ (N : ℝ) * Real.log 4 := by
  have hprim_eq : ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p = primorial N := by
    unfold primorial
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpN⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hpN, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  have hle_nat : (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p) ≤ 4 ^ N := by
    rw [hprim_eq]; exact primorial_le_four_pow N
  have hpos_nat : 0 < ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hpos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast hpos_nat
  have hle : ((∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ N := by
    exact_mod_cast hle_nat
  have hlog := Real.log_le_log hpos hle
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero),
    Real.log_pow] at hlog
  exact hlog

private lemma sum_log_div_prime_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (N : ℝ) + Real.log 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdvd := prod_prime_pow_dvd_factorial N
  have hfac_le : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
  have hprod_le_nat : (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p)) ≤ N ^ N :=
    (Nat.le_of_dvd (Nat.factorial_pos N) hdvd).trans hfac_le
  have hprod_pos_nat : 0 < ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p) : ℕ) : ℝ) := by
    exact_mod_cast hprod_pos_nat
  have hprod_le : ((∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p) : ℕ) : ℝ) ≤ (N : ℝ) ^ N := by
    exact_mod_cast hprod_le_nat
  have hlog := Real.log_le_log hprod_pos hprod_le
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (pow_pos (Finset.mem_filter.mp hp).2.pos _).ne'), Real.log_pow] at hlog
  have hlog_lhs :
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log ((p ^ (N / p) : ℕ) : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog_lhs] at hlog
  have hfloor : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤ ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ hlogp
    have hlt : N < (N / p + 1) * p := by
      have h1 := Nat.div_add_mod N p
      have h2 := Nat.mod_lt N hp_pr.pos
      rw [mul_comm] at h1
      nlinarith
    have hltR : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
    have hdiv : (N : ℝ) / (p : ℝ) < ((N / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hp_pos).mpr hltR
    linarith
  have hsum1 :
      (N : ℝ) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (N : ℝ) * Real.log (N : ℝ) := by
    have hEq :
        (N : ℝ) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hEq]
    exact (Finset.sum_le_sum hfloor).trans hlog
  have hsum2 := sum_log_primes_le N
  have hmul : (N : ℝ) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
      (N : ℝ) * (Real.log (N : ℝ) + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left hmul hNpos

private noncomputable def Slog (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma Slog_diff (n : ℕ) (hn : 2 ≤ n) :
    Slog n - Slog (n - 1) = if Nat.Prime n then Real.log (n : ℝ) / (n : ℝ) else 0 := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  unfold Slog
  rw [hIcc, Finset.filter_insert]
  split_ifs with hpr
  · have hnot' : n ∉ (Finset.Icc 1 (n - 1)).filter Nat.Prime :=
      fun h => hnot (Finset.mem_filter.mp h).1
    rw [Finset.sum_insert hnot']
    ring
  · ring

private lemma sum_inv_primes_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (N : ℝ)) + 6 := by
  have hsplit2 :
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      (1 : ℝ) / 2 + ∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hEq : (Finset.Icc 1 N).filter Nat.Prime =
        insert 2 ((Finset.Icc 3 N).filter Nat.Prime) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hp1, hpN⟩, hpr⟩
        have hp2 := hpr.two_le
        rcases eq_or_lt_of_le hp2 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨by omega, hpN⟩, hpr⟩
      · rintro (rfl | ⟨⟨hp3, hpN⟩, hpr⟩)
        · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hpN⟩, hpr⟩
    have hnot2 : 2 ∉ (Finset.Icc 3 N).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hEq, Finset.sum_insert hnot2]
    norm_num
  have htail_eq :
      (∑ p ∈ (Finset.Icc 3 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      ∑ n ∈ Finset.Icc 3 N, (Slog n - Slog (n - 1)) / Real.log (n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [Slog_diff n (by omega)]
    split_ifs with hpr
    · have hlogn : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hlogn]
    · simp
  have habel : ∀ M : ℕ, 3 ≤ M →
      (∑ n ∈ Finset.Icc 3 M, (Slog n - Slog (n - 1)) / Real.log (n : ℝ)) =
      Slog M / Real.log (M : ℝ) - Slog 2 / Real.log 3 +
        ∑ n ∈ Finset.Icc 3 (M - 1),
          Slog n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 3
      · have hm : m = 2 := by omega
        subst hm
        simp [sub_div]
      · push Not at hm3
        have hIcc1 : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : m + 1 ∉ Finset.Icc 3 m := by simp only [Finset.mem_Icc]; omega
        have hIcc2 : Finset.Icc 3 m = insert m (Finset.Icc 3 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : m ∉ Finset.Icc 3 (m - 1) := by simp only [Finset.mem_Icc]; omega
        rw [hIcc1, Finset.sum_insert hnot1, ih hm3, show m + 1 - 1 = m by omega,
          hIcc2, Finset.sum_insert hnot2]
        ring
  have hstep_le : ∀ n ∈ Finset.Icc 3 (N - 1),
      Slog n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) +
      Real.log 4 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hln_pos hln_le
      linarith
    have hSn : Slog n ≤ Real.log (n : ℝ) + Real.log 4 := sum_log_div_prime_le n (by omega)
    have h1 : Slog n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) +
        Real.log 4 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hSn hdiff_nn
      linarith
    have hlog_ineq :
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      have hratio_pos : 0 < Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) :=
        div_pos hln_pos hln1_pos
      have h2 := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div hln_pos.ne' hln1_pos.ne'] at h2
      have h3 : Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
        field_simp [hln_pos.ne', hln1_pos.ne']
      linarith
    linarith
  have htelescope : ∀ (f : ℕ → ℝ) (M : ℕ), 3 ≤ M →
      (∑ n ∈ Finset.Icc 3 (M - 1), (f (n + 1) - f n)) = f M - f 3 := by
    intro f M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 3
      · have hm : m = 2 := by omega
        subst hm
        simp
      · push Not at hm3
        have hIcc : Finset.Icc 3 m = insert m (Finset.Icc 3 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m ∉ Finset.Icc 3 (m - 1) := by simp only [Finset.mem_Icc]; omega
        rw [show m + 1 - 1 = m by omega, hIcc, Finset.sum_insert hnot, ih hm3]
        ring
  have hsum_le :
      (∑ n ∈ Finset.Icc 3 (N - 1),
        Slog n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) ≤
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 3)) +
      Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 3 (N - 1),
            ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) +
             Real.log 4 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hstep_le
      _ = (∑ n ∈ Finset.Icc 3 (N - 1),
            (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
          Real.log 4 * ∑ n ∈ Finset.Icc 3 (N - 1),
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 3)) +
          Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) := by
          have ht1 := htelescope (fun n => Real.log (Real.log (n : ℝ))) N hN
          have ht2 := htelescope (fun n => -(1 / Real.log (n : ℝ))) N hN
          have ht2' : (∑ n ∈ Finset.Icc 3 (N - 1),
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
              1 / Real.log 3 - 1 / Real.log (N : ℝ) := by
            have hcongr : (∑ n ∈ Finset.Icc 3 (N - 1),
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
                ∑ n ∈ Finset.Icc 3 (N - 1),
                  (-(1 / Real.log ((n + 1 : ℕ) : ℝ)) - -(1 / Real.log (n : ℝ))) :=
              Finset.sum_congr rfl fun _ _ => by ring
            rw [hcongr, ht2]
            norm_num
            ring
          rw [ht1, ht2']
          norm_num
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  have hlog4_lt2 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
    have := Real.log_lt_log (by norm_num) h4
    rwa [Real.log_exp] at this
  have hloglog3_nn : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg hlog3_gt1.le
  have hlogN_ge : Real.log 3 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hSN_div : Slog N / Real.log (N : ℝ) ≤ 1 + Real.log 4 / Real.log (N : ℝ) := by
    have h1 := sum_log_div_prime_le N (by omega)
    have h2 := div_le_div_of_nonneg_right h1 hlogN_pos.le
    rw [add_div, div_self hlogN_pos.ne'] at h2
    exact h2
  have hS2_nn : 0 ≤ Slog 2 / Real.log 3 := by
    refine div_nonneg ?_ (by linarith)
    unfold Slog
    exact Finset.sum_nonneg fun p hp =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
        (Nat.cast_nonneg p)
  have hlog4_div : Real.log 4 / Real.log 3 < 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hlog4_divN : Real.log 4 / Real.log (N : ℝ) ≤ Real.log 4 / Real.log 3 :=
    div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by linarith) hlogN_ge
  rw [hsplit2, htail_eq, habel N hN]
  have h1 : Real.log 4 * (1 / Real.log 3 - 1 / Real.log (N : ℝ)) =
      Real.log 4 / Real.log 3 - Real.log 4 / Real.log (N : ℝ) := by ring
  linarith

private lemma exp_sub_one_le_linear {s M : ℝ} (hs0 : 0 ≤ s) (hsM : s ≤ M) (hM : 0 < M) :
    Real.exp s - 1 ≤ (Real.exp M - 1) / M * s := by
  have hconv := convexOn_exp
  have ha : 0 ≤ 1 - s / M := by
    have : s / M ≤ 1 := (div_le_one hM).mpr hsM
    linarith
  have hb : 0 ≤ s / M := div_nonneg hs0 hM.le
  have hab : (1 - s / M) + s / M = 1 := by ring
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ M) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hineq
  have harg : s / M * M = s := div_mul_cancel₀ s hM.ne'
  rw [harg] at hineq
  have hEq : (1 - s / M) + s / M * Real.exp M - 1 = (Real.exp M - 1) / M * s := by ring
  linarith

private lemma prod_one_add_eq_sum_powerset {α : Type*} (P : Finset α) (g : α → ℝ) :
    ∏ p ∈ P, (1 + g p) = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, ih, Finset.powerset_insert]
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h2
      exact hat (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have h2 : (∑ S ∈ t.powerset, ∏ p ∈ insert a S, g p) =
          g a * ∑ S ∈ t.powerset, ∏ p ∈ S, g p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => hat (Finset.mem_powerset.mp hS h)
        exact Finset.prod_insert haS
      rw [h2]; ring
    · intro S1 hS1 S2 hS2 heq
      have h1 : a ∉ S1 := fun h => hat (Finset.mem_powerset.mp hS1 h)
      have h2 : a ∉ S2 := fun h => hat (Finset.mem_powerset.mp hS2 h)
      have h := congrArg (fun T => T.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h

end SmoothTriplesRankinDivisorTailProof

theorem Conjectures.Erdos.SmoothTriplesRankinDivisorTail : (by
  classical
  exact
    ∀ (u ξ ε : ℝ), 0 < u → 0 < ξ → 0 < ε →
    ∀ᶠ T : ℝ in Filter.atTop, ∀ H : ℕ,
      let W := Real.log T
      let Y := Real.exp (ξ * T * W / Real.log W)
      let I := (Finset.Icc 1 H).filter (fun d : ℕ =>
        Y < (d : ℝ) ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp T)
      (∑ d ∈ I, u ^ d.primeFactors.card / (d : ℝ)) ≤
        T ^ (u - 9 * ξ / 10 + ε)) := by
  classical
  intro u ξ ε hu hξ hε
  -- Choose threshold T0 so W = log T is large enough
  set W0 : ℝ := max 4 (max (12 * u / ε) ((4 * u / ε) ^ (10 : ℕ)))
  have hW0_ge4 : 4 ≤ W0 := le_max_left _ _
  have hW0_ge1 : 12 * u / ε ≤ W0 := (le_max_left _ _).trans (le_max_right _ _)
  have hW0_ge2 : (4 * u / ε) ^ (10 : ℕ) ≤ W0 := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [Filter.eventually_ge_atTop (Real.exp W0)] with T hT
  intro H
  dsimp only
  set W : ℝ := Real.log T
  have hW_ge : W0 ≤ W := by
    have h1 := Real.log_le_log (Real.exp_pos W0) hT
    rwa [Real.log_exp] at h1
  have hW_ge4 : 4 ≤ W := hW0_ge4.trans hW_ge
  have hW_pos : 0 < W := by linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos W0) hT
  have hT_ge4 : 4 ≤ T := by
    have h1 : 4 ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    have h2 : Real.exp 4 ≤ Real.exp W0 := Real.exp_le_exp.mpr hW0_ge4
    linarith
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  set Y : ℝ := Real.exp (ξ * T * W / Real.log W)
  have hY_pos : 0 < Y := Real.exp_pos _
  set α : ℝ := (9 / 10 : ℝ) * Real.log W / T
  have hα_pos : 0 < α := by positivity
  set N : ℕ := ⌊Real.exp T⌋₊
  have hN_ge3 : 3 ≤ N := by
    have h3 : (3 : ℝ) ≤ Real.exp T := by
      have := Real.add_one_le_exp T; linarith
    exact Nat.le_floor h3
  have hN_le_expT : (N : ℝ) ≤ Real.exp T := Nat.floor_le (Real.exp_pos T).le
  have hlogN_le_T : Real.log (N : ℝ) ≤ T := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 := Real.log_le_log hNpos hN_le_expT
    rwa [Real.log_exp] at h1
  set P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
  set I : Finset ℕ := (Finset.Icc 1 H).filter (fun d : ℕ =>
    Y < (d : ℝ) ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp T)
  -- Step 1: Rankin's trick
  have hrankin :
      (∑ d ∈ I, u ^ d.primeFactors.card / (d : ℝ)) ≤
      Y ^ (-α) * ∑ d ∈ I, u ^ d.primeFactors.card / (d : ℝ) ^ (1 - α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd' := Finset.mem_filter.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hd'.1).1
    have hYd : Y < (d : ℝ) := hd'.2.1
    have hpow_ge : (1 : ℝ) ≤ ((d : ℝ) / Y) ^ α := by
      have hge1 : (1 : ℝ) ≤ (d : ℝ) / Y := (one_le_div hY_pos).mpr hYd.le
      exact Real.one_le_rpow hge1 hα_pos.le
    have hsplit : ((d : ℝ) / Y) ^ α / (d : ℝ) = Y ^ (-α) / (d : ℝ) ^ (1 - α) := by
      rw [Real.div_rpow hd_pos.le hY_pos.le, Real.rpow_neg hY_pos.le,
        Real.rpow_sub hd_pos, Real.rpow_one]
      have hdα : (d : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hd_pos α).ne'
      have hYα : Y ^ α ≠ 0 := (Real.rpow_pos_of_pos hY_pos α).ne'
      field_simp [hd_pos.ne', hdα, hYα]
    calc
      u ^ d.primeFactors.card / (d : ℝ)
          = u ^ d.primeFactors.card * (1 / (d : ℝ)) := by ring
      _ ≤ u ^ d.primeFactors.card * (((d : ℝ) / Y) ^ α / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_ge hd_pos.le) (by positivity)
      _ = Y ^ (-α) * (u ^ d.primeFactors.card / (d : ℝ) ^ (1 - α)) := by
          rw [hsplit]; ring
  -- Step 2: Embed I into P.powerset via d ↦ d.primeFactors
  have hsum_powerset :
      (∑ d ∈ I, u ^ d.primeFactors.card / (d : ℝ) ^ (1 - α)) ≤
      ∑ S ∈ P.powerset, ∏ p ∈ S, (u / (p : ℝ) ^ (1 - α)) := by
    have hinj : Set.InjOn Nat.primeFactors (I : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      have hsq1 : Squarefree d1 := (Finset.mem_filter.mp hd1).2.2.1
      have hsq2 : Squarefree d2 := (Finset.mem_filter.mp hd2).2.2.1
      have h1 := Nat.prod_primeFactors_of_squarefree hsq1
      have h2 := Nat.prod_primeFactors_of_squarefree hsq2
      rw [← h1, heq, h2]
    have hmaps : ∀ d ∈ I, d.primeFactors ∈ P.powerset := by
      intro d hd
      rw [Finset.mem_powerset]
      intro p hp
      have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_le : (p : ℝ) ≤ Real.exp T := (Finset.mem_filter.mp hd).2.2.2 p hp
      have hp_leN : p ≤ N := Nat.le_floor hp_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_lt.le, hp_leN⟩, hp_pr⟩
    have hterm_eq : ∀ d ∈ I,
        u ^ d.primeFactors.card / (d : ℝ) ^ (1 - α) =
        ∏ p ∈ d.primeFactors, (u / (p : ℝ) ^ (1 - α)) := by
      intro d hd
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.2.1
      have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
      have hrpow_prod : (d : ℝ) ^ (1 - α) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (1 - α) := by
        conv_lhs => rw [← hd_prod, Nat.cast_prod]
        have haux : ∀ s : Finset ℕ, (∀ p ∈ s, (0 : ℝ) ≤ (p : ℝ)) →
            (∏ p ∈ s, (p : ℝ)) ^ (1 - α) = ∏ p ∈ s, (p : ℝ) ^ (1 - α) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a t hat ih =>
            intro hnn
            rw [Finset.prod_insert hat, Finset.prod_insert hat,
              Real.mul_rpow (hnn a (Finset.mem_insert_self a t))
                (Finset.prod_nonneg fun b hb => hnn b (Finset.mem_insert_of_mem hb)),
              ih fun b hb => hnn b (Finset.mem_insert_of_mem hb)]
        exact haux _ fun p _ => Nat.cast_nonneg p
      rw [hrpow_prod, Finset.prod_div_distrib, Finset.prod_const]
    calc
      (∑ d ∈ I, u ^ d.primeFactors.card / (d : ℝ) ^ (1 - α))
          = ∑ d ∈ I, ∏ p ∈ d.primeFactors, (u / (p : ℝ) ^ (1 - α)) :=
            Finset.sum_congr rfl hterm_eq
      _ = ∑ S ∈ I.image Nat.primeFactors, ∏ p ∈ S, (u / (p : ℝ) ^ (1 - α)) :=
            (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, (u / (p : ℝ) ^ (1 - α))) hinj).symm
      _ ≤ ∑ S ∈ P.powerset, ∏ p ∈ S, (u / (p : ℝ) ^ (1 - α)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro S hS
              obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS
              exact hmaps d hd
            · intro S _ _
              exact Finset.prod_nonneg fun p _ => div_nonneg hu.le (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  -- Step 3: Euler product ≤ exp(u * ∑_{p ∈ P} p^(α - 1))
  have heuler :
      (∑ S ∈ P.powerset, ∏ p ∈ S, (u / (p : ℝ) ^ (1 - α))) ≤
      Real.exp (u * ∑ p ∈ P, (p : ℝ) ^ α / (p : ℝ)) := by
    rw [← SmoothTriplesRankinDivisorTailProof.prod_one_add_eq_sum_powerset,
      Finset.mul_sum, Real.exp_sum]
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
        ∏ p ∈ s, (1 + u / (p : ℝ) ^ (1 - α)) ≤ ∏ p ∈ s, Real.exp (u * ((p : ℝ) ^ α / (p : ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t hat ih =>
        intro hpr
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        have ha_pr := hpr a (Finset.mem_insert_self a t)
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pr.pos
        have hEq : u / (a : ℝ) ^ (1 - α) = u * ((a : ℝ) ^ α / (a : ℝ)) := by
          rw [Real.rpow_sub ha_pos, Real.rpow_one]
          have haα : (a : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos ha_pos α).ne'
          field_simp [ha_pos.ne', haα]
        have h1 : 1 + u / (a : ℝ) ^ (1 - α) ≤ Real.exp (u * ((a : ℝ) ^ α / (a : ℝ))) := by
          rw [hEq, add_comm]
          exact Real.add_one_le_exp _
        have hnn : 0 ≤ ∏ p ∈ t, (1 + u / (p : ℝ) ^ (1 - α)) :=
          Finset.prod_nonneg fun p _ => by
            have : 0 ≤ u / (p : ℝ) ^ (1 - α) := div_nonneg hu.le (Real.rpow_nonneg (Nat.cast_nonneg p) _)
            linarith
        exact mul_le_mul h1 (ih fun p hp => hpr p (Finset.mem_insert_of_mem hp)) hnn (Real.exp_pos _).le
    exact haux P fun p hp => (Finset.mem_filter.mp hp).2
  -- Step 4: Bound ∑_{p ∈ P} p^α / p ≤ W + (ε / u) * W
  have hprime_sum :
      (∑ p ∈ P, (p : ℝ) ^ α / (p : ℝ)) ≤ (1 + ε / u) * W := by
    have hsplit : (∑ p ∈ P, (p : ℝ) ^ α / (p : ℝ)) =
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P, ((p : ℝ) ^ α - 1) / (p : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit]
    have hpart1 : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ≤ W + 6 := by
      have h1 := SmoothTriplesRankinDivisorTailProof.sum_inv_primes_le N hN_ge3
      have hlogN_pos : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hloglog : Real.log (Real.log (N : ℝ)) ≤ W := Real.log_le_log hlogN_pos hlogN_le_T
      linarith
    have hpart2 : (∑ p ∈ P, ((p : ℝ) ^ α - 1) / (p : ℝ)) ≤ 2 * W ^ (9 / 10 : ℝ) := by
      have hM : α * T = (9 / 10 : ℝ) * Real.log W := by
        unfold α; field_simp [hT_pos.ne']
      have hM_pos : 0 < α * T := by rw [hM]; positivity
      have hexpM : Real.exp (α * T) = W ^ (9 / 10 : ℝ) := by
        rw [hM, mul_comm, Real.rpow_def_of_pos hW_pos]
      have hterm : ∀ p ∈ P,
          ((p : ℝ) ^ α - 1) / (p : ℝ) ≤ (W ^ (9 / 10 : ℝ) / T) * (Real.log (p : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp_pr := (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
        have hp_leN : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
        have hlogp_le : Real.log (p : ℝ) ≤ T := (Real.log_le_log hp_pos hp_leN).trans hlogN_le_T
        have h1 : (p : ℝ) ^ α - 1 ≤ (Real.exp (α * T) - 1) / (α * T) * (α * Real.log (p : ℝ)) := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm (Real.log (p : ℝ)) α]
          exact SmoothTriplesRankinDivisorTailProof.exp_sub_one_le_linear
            (mul_nonneg hα_pos.le hlogp_nn) (mul_le_mul_of_nonneg_left hlogp_le hα_pos.le) hM_pos
        have h2 : (Real.exp (α * T) - 1) / (α * T) * (α * Real.log (p : ℝ)) ≤
            (W ^ (9 / 10 : ℝ) / T) * Real.log (p : ℝ) := by
          rw [hexpM]
          have hsimp : (W ^ (9 / 10 : ℝ) - 1) / (α * T) * (α * Real.log (p : ℝ)) =
              ((W ^ (9 / 10 : ℝ) - 1) / T) * Real.log (p : ℝ) := by
            field_simp [hα_pos.ne', hT_pos.ne']
          rw [hsimp]
          refine mul_le_mul_of_nonneg_right ?_ hlogp_nn
          exact div_le_div_of_nonneg_right (by linarith) hT_pos.le
        have h3 : (p : ℝ) ^ α - 1 ≤ (W ^ (9 / 10 : ℝ) / T) * Real.log (p : ℝ) := h1.trans h2
        have h4 := div_le_div_of_nonneg_right h3 hp_pos.le
        rwa [mul_div_assoc] at h4
      calc
        ∑ p ∈ P, ((p : ℝ) ^ α - 1) / (p : ℝ)
            ≤ ∑ p ∈ P, (W ^ (9 / 10 : ℝ) / T) * (Real.log (p : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum hterm
        _ = (W ^ (9 / 10 : ℝ) / T) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (W ^ (9 / 10 : ℝ) / T) * (Real.log (N : ℝ) + Real.log 4) :=
              mul_le_mul_of_nonneg_left
                (SmoothTriplesRankinDivisorTailProof.sum_log_div_prime_le N (by omega))
                (by positivity)
        _ ≤ (W ^ (9 / 10 : ℝ) / T) * (2 * T) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hlog4 : Real.log 4 ≤ 4 := by
                have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
              linarith
        _ = 2 * W ^ (9 / 10 : ℝ) := by field_simp [hT_pos.ne']
    have h6_le : (6 : ℝ) ≤ (ε / (2 * u)) * W := by
      have h1 : 12 * u / ε ≤ W := hW0_ge1.trans hW_ge
      have h2 := (div_le_iff₀ hε).mp h1
      have h3 : (6 : ℝ) * (2 * u) ≤ ε * W := by linarith
      have h4 : (6 : ℝ) ≤ ε * W / (2 * u) := (le_div_iff₀ (by positivity)).mpr h3
      have h5 : ε * W / (2 * u) = (ε / (2 * u)) * W := by ring
      linarith
    have hW910_le : 2 * W ^ (9 / 10 : ℝ) ≤ (ε / (2 * u)) * W := by
      have h1 : (4 * u / ε) ^ (10 : ℕ) ≤ W := hW0_ge2.trans hW_ge
      have h2 : (4 * u / ε) ≤ W ^ (1 / 10 : ℝ) := by
        have hnn : (0 : ℝ) ≤ 4 * u / ε := by positivity
        have hpow := Real.rpow_le_rpow (pow_nonneg hnn 10) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn] at hpow
        norm_num at hpow
        exact hpow
      have h3 : 2 * W ^ (9 / 10 : ℝ) * (4 * u / ε) ≤ 2 * W ^ (9 / 10 : ℝ) * W ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hWsum : W ^ (9 / 10 : ℝ) * W ^ (1 / 10 : ℝ) = W := by
        rw [← Real.rpow_add hW_pos]; norm_num
      have h4 : 2 * W ^ (9 / 10 : ℝ) * (4 * u / ε) ≤ 2 * W := by
        calc 2 * W ^ (9 / 10 : ℝ) * (4 * u / ε)
            ≤ 2 * W ^ (9 / 10 : ℝ) * W ^ (1 / 10 : ℝ) := h3
          _ = 2 * (W ^ (9 / 10 : ℝ) * W ^ (1 / 10 : ℝ)) := by ring
          _ = 2 * W := by rw [hWsum]
      have h5 : 2 * W ^ (9 / 10 : ℝ) ≤ 2 * W / (4 * u / ε) :=
        (le_div_iff₀ (by positivity)).mpr h4
      have h6 : 2 * W / (4 * u / ε) = (ε / (2 * u)) * W := by
        field_simp [hu.ne', hε.ne']
        ring
      linarith
    have hsum_eps : W + (ε / (2 * u)) * W + (ε / (2 * u)) * W = (1 + ε / u) * W := by ring
    linarith
  -- Step 5: Combine everything
  have hY_rpow : Y ^ (-α) = T ^ (-(9 * ξ / 10) : ℝ) := by
    unfold Y
    rw [← Real.exp_mul, Real.rpow_def_of_pos hT_pos]
    congr 1
    unfold α
    field_simp [hT_pos.ne', hlogW_pos.ne']
    ring
  have hexp_bound : Real.exp (u * ∑ p ∈ P, (p : ℝ) ^ α / (p : ℝ)) ≤ T ^ (u + ε) := by
    have h1 : u * ∑ p ∈ P, (p : ℝ) ^ α / (p : ℝ) ≤ (u + ε) * W := by
      have h2 := mul_le_mul_of_nonneg_left hprime_sum hu.le
      have h3 : u * ((1 + ε / u) * W) = (u + ε) * W := by field_simp [hu.ne']
      rwa [h3] at h2
    rw [Real.rpow_def_of_pos hT_pos, mul_comm W (u + ε)]
    exact Real.exp_le_exp.mpr h1
  calc
    ∑ d ∈ I, u ^ d.primeFactors.card / (d : ℝ)
        ≤ Y ^ (-α) * ∑ d ∈ I, u ^ d.primeFactors.card / (d : ℝ) ^ (1 - α) := hrankin
    _ ≤ Y ^ (-α) * ∑ S ∈ P.powerset, ∏ p ∈ S, (u / (p : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left hsum_powerset (Real.rpow_nonneg hY_pos.le _)
    _ ≤ Y ^ (-α) * Real.exp (u * ∑ p ∈ P, (p : ℝ) ^ α / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left heuler (Real.rpow_nonneg hY_pos.le _)
    _ ≤ T ^ (-(9 * ξ / 10) : ℝ) * T ^ (u + ε) := by
          rw [hY_rpow]
          exact mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg hT_pos.le _)
    _ = T ^ (u - 9 * ξ / 10 + ε) := by
          rw [← Real.rpow_add hT_pos]
          congr 1
          ring
