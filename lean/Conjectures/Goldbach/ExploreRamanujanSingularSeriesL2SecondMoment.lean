import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset ArithmeticFunction

namespace Conjectures.Goldbach

private def divisorWeight (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ n then (d : ℝ) else 0, by split <;> simp⟩

private lemma divisorWeight_mul (n : ℕ) : (divisorWeight n).IsMultiplicative := by
  refine ⟨by simp [divisorWeight], fun {a b} hab => ?_⟩
  change (if a * b ∣ n then ((a * b : ℕ) : ℝ) else 0) =
    (if a ∣ n then (a : ℝ) else 0) * (if b ∣ n then (b : ℝ) else 0)
  have hd : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [hd, ha, hb]

private noncomputable def ramanujan (n : ℕ) : ArithmeticFunction ℝ :=
  divisorWeight n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

private lemma ramanujan_apply (q n : ℕ) (hq : q ≠ 0) :
    ramanujan n q =
      ∑ d ∈ (q.gcd n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ) := by
  rw [ramanujan, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (f := fun a b => divisorWeight n a * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) b)]
  simp only [divisorWeight, ArithmeticFunction.coe_mk, ArithmeticFunction.intCoe_apply,
    ite_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, Nat.gcd_ne_zero_left hq⟩, fun h => ⟨⟨h.1.1, hq⟩, h.1.2⟩⟩

private noncomputable def normalized (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => ramanujan n q / (Nat.totient q : ℝ) ^ 2, by simp⟩

private lemma normalized_mul (n : ℕ) : (normalized n).IsMultiplicative := by
  have hm : (ramanujan n).IsMultiplicative :=
    (divisorWeight_mul n).mul ArithmeticFunction.isMultiplicative_moebius.intCast
  refine ⟨?_, fun {a b} hab => ?_⟩
  · change ramanujan n 1 / (Nat.totient 1 : ℝ) ^ 2 = 1
    simp [hm.map_one]
  · change ramanujan n (a * b) / (Nat.totient (a * b) : ℝ) ^ 2 =
      ramanujan n a / (Nat.totient a : ℝ) ^ 2 * (ramanujan n b / (Nat.totient b : ℝ) ^ 2)
    rw [hm.map_mul_of_coprime hab, Nat.totient_mul hab, Nat.cast_mul, mul_pow, mul_div_mul_comm]

private lemma ramanujan_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ramanujan n p = if p ∣ n then (p : ℝ) - 1 else -1 := by
  rw [ramanujan, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (f := fun a b => divisorWeight n a * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) b),
    hp.divisors]
  rw [Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
  simp only [divisorWeight, ArithmeticFunction.coe_mk, ArithmeticFunction.intCoe_apply,
    Nat.div_one, Nat.div_self hp.pos, one_dvd, ite_true, Nat.cast_one,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one,
    Int.cast_neg, Int.cast_one, one_mul, mul_one]
  split <;> ring

private lemma prod_dvd_iff {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  refine ⟨fun hd p hp => (Finset.dvd_prod_of_mem id hp).trans hd, ?_⟩
  intro hd
  by_cases hn : n = 0
  · simp [hn]
  · exact (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp =>
      Nat.mem_primeFactors.mpr ⟨hs p hp, hd p hp, hn⟩)).trans (Nat.prod_primeFactors_dvd n)

private lemma average_indicator {M d : ℕ} (hM : 0 < M) (hd : d ∣ M) (w : ℝ) :
    (1 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (if d ∣ n then w else 0) = w / (d : ℝ) := by
  classical
  have hset : (Finset.Icc 1 M).filter (fun n => d ∣ n) =
      (Finset.range M.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hM.ne' hd
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hcast : (↑(M / d) : ℝ) * (d : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [← Finset.sum_filter, hset, Finset.sum_const, Nat.card_multiples', nsmul_eq_mul]
  apply (eq_div_iff hdR).mpr
  calc
    _ = ((↑(M / d) : ℝ) * d / M) * w := by
      simp only [div_eq_mul_inv]
      ring
    _ = w := by rw [hcast, div_self hMR, one_mul]

private lemma average_product {M : ℕ} (hM : 0 < M) (hM' : Squarefree M) (a b : ℕ → ℝ) :
    (1 / (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
      ∏ p ∈ M.primeFactors, ((if p ∣ n then b p else 0) + a p) =
    ∏ p ∈ M.primeFactors, (b p / (p : ℝ) + a p) := by
  classical
  let s := M.primeFactors
  change _ * (∑ n ∈ Finset.Icc 1 M, ∏ p ∈ s, ((if p ∣ n then b p else 0) + a p)) =
    ∏ p ∈ s, (b p / (p : ℝ) + a p)
  have expand (n : ℕ) :
      (∏ p ∈ s, ((if p ∣ n then b p else 0) + a p)) =
      ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ∣ n then
        (∏ p ∈ t, b p) * (∏ p ∈ s \ t, a p) else 0 := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hprime : ∀ p ∈ t, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
    by_cases hall : ∀ p ∈ t, p ∣ n
    · rw [ite_eq_left ((prod_dvd_iff hprime n).mpr hall)]
      congr 1
      exact Finset.prod_congr rfl fun p hp => ite_eq_left (hall p hp)
    · rw [ite_eq_right (mt (prod_dvd_iff hprime n).mp hall)]
      push Not at hall
      obtain ⟨p, hp, hpd⟩ := hall
      rw [Finset.prod_eq_zero hp (ite_eq_right hpd), zero_mul]
  simp_rw [expand]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.prod_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hd : (∏ p ∈ t, p) ∣ M := by
    rw [← Nat.prod_primeFactors_of_squarefree hM']
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
  rw [average_indicator hM hd, Nat.cast_prod, Finset.prod_div_distrib, mul_div_right_comm]

private noncomputable def localBase (p : ℕ) : ℝ :=
  (1 - 1 / ((p : ℝ) - 1) ^ 2) ^ 2

private noncomputable def localDelta (p : ℕ) : ℝ :=
  (1 + 1 / ((p : ℝ) - 1)) ^ 2 - localBase p

private lemma normalized_prime_sq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (1 + normalized n p) ^ 2 = (if p ∣ n then localDelta p else 0) + localBase p := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsub : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hpR.ne'
  change (1 + ramanujan n p / (Nat.totient p : ℝ) ^ 2) ^ 2 = _
  rw [ramanujan_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, ite_eq_left hd, localDelta, sub_add_cancel]
    rw [pow_two ((p : ℝ) - 1), div_mul_eq_div_div, div_self hsub]
  · rw [ite_eq_right hd, ite_eq_right hd, zero_add, localBase, neg_div]
    rfl

private lemma local_average {p : ℕ} (hp : p.Prime) :
    localDelta p / (p : ℝ) + localBase p = 1 + 1 / ((p : ℝ) - 1) ^ 3 := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsub : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hpR.ne'
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans hpR).ne'
  unfold localDelta localBase
  rw [← eq_sub_iff_add_eq]
  apply (div_eq_iff hp0).mpr
  simp only [one_div, ← inv_pow]
  set t : ℝ := ((p : ℝ) - 1)⁻¹ with ht
  have hpt : (p : ℝ) * t = 1 + t := by
    calc
      _ = ((p : ℝ) - 1 + 1) * t := by rw [sub_add_cancel]
      _ = _ := by rw [add_mul, one_mul, ht, mul_inv_cancel₀ hsub]
  calc
    _ = (1 + t) * (t ^ 2 + 2 * t - t ^ 3) := by ring
    _ = ((p : ℝ) * t) * (t ^ 2 + 2 * t - t ^ 3) := by rw [hpt]
    _ = _ := by ring

end Conjectures.Goldbach

theorem Conjectures.Goldbach.ExploreRamanujanSingularSeriesL2SecondMoment : (letI := Classical.propDecidable;
∀ (M : ℕ), 0 < M → Squarefree M → let c : ℕ → ℕ → ℝ := fun q m => Finset.sum (Nat.divisors (Nat.gcd q m)) (fun d => (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)); let S : ℕ → ℝ := fun n => Finset.sum (Nat.divisors M) (fun q => c q n / (Nat.totient q : ℝ) ^ 2); (1 / (M : ℝ)) * Finset.sum (Finset.Icc 1 M) (fun n => (S n) ^ 2) = Finset.prod M.primeFactors (fun p => 1 + 1 / ((p : ℝ) - 1) ^ 3)) := by
  intro M hM hM'
  classical
  change (1 / (M : ℝ)) * (∑ n ∈ Finset.Icc 1 M,
    (∑ q ∈ M.divisors, (∑ d ∈ (q.gcd n).divisors,
      (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) / (Nat.totient q : ℝ) ^ 2) ^ 2) = _
  have hseries (n : ℕ) :
      (∑ q ∈ M.divisors, (∑ d ∈ (q.gcd n).divisors,
        (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)) / (Nat.totient q : ℝ) ^ 2) =
      ∏ p ∈ M.primeFactors, (1 + Conjectures.Goldbach.normalized n p) := by
    rw [(Conjectures.Goldbach.normalized_mul n).prodPrimeFactors_one_add_of_squarefree hM']
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 := ne_zero_of_dvd_ne_zero hM.ne' (Nat.dvd_of_mem_divisors hq)
    rw [← Conjectures.Goldbach.ramanujan_apply q n hq0]
    rfl
  simp_rw [hseries, ← Finset.prod_pow]
  have hpoint (n : ℕ) :
      (∏ p ∈ M.primeFactors, (1 + Conjectures.Goldbach.normalized n p) ^ 2) =
      ∏ p ∈ M.primeFactors, ((if p ∣ n then Conjectures.Goldbach.localDelta p else 0) +
        Conjectures.Goldbach.localBase p) :=
    Finset.prod_congr rfl fun p hp =>
      Conjectures.Goldbach.normalized_prime_sq (Nat.prime_of_mem_primeFactors hp) n
  simp_rw [hpoint]
  rw [Conjectures.Goldbach.average_product hM hM']
  exact Finset.prod_congr rfl fun p hp =>
    Conjectures.Goldbach.local_average (Nat.prime_of_mem_primeFactors hp)
