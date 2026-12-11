import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

theorem Conjectures.Goldbach.SynthRamanujanSumEulerProductSingularSeries : (letI := Classical.propDecidable;
∀ (P n : ℕ), 0 < P → Squarefree P → let c : ℕ → ℕ → ℝ := fun q m => Finset.sum (Nat.divisors (Nat.gcd q m)) (fun d => (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)); Finset.sum (Nat.divisors P) (fun q => c q n / (Nat.totient q : ℝ) ^ 2) = Finset.prod P.primeFactors (fun p => if p ∣ n then 1 + 1 / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) ∧ (2 ∣ P → Odd n → Finset.sum (Nat.divisors P) (fun q => c q n / (Nat.totient q : ℝ) ^ 2) = 0)) := by
  classical
  intro P n hP hSquarefree c
  let g : ArithmeticFunction ℝ := ⟨fun d => if d ∣ n then (d : ℝ) else 0, by simp⟩
  have hg : g.IsMultiplicative := by
    refine ⟨by simp [g], ?_⟩
    intro a b hab
    change (if a * b ∣ n then (↑(a * b) : ℝ) else 0) =
      (if a ∣ n then (a : ℝ) else 0) * (if b ∣ n then (b : ℝ) else 0)
    have hdvd : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right a b) h, dvd_trans (dvd_mul_left b a) h⟩,
        fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [hdvd, ha, hb, Nat.cast_mul]
  let mu : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have hmu : mu.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
  have hc (q : ℕ) : (g * mu) q = c q n := by
    by_cases hq : q = 0
    · subst q
      simp [c]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => g a * mu b)]
    change (∑ d ∈ q.divisors, (if d ∣ n then (d : ℝ) else 0) * mu (q / d)) =
      ∑ d ∈ (q.gcd n).divisors, (d : ℝ) * (ArithmeticFunction.moebius (q / d) : ℝ)
    have hdiv : (q.gcd n).divisors = q.divisors.filter (· ∣ n) := by
      ext d
      simp [Nat.mem_divisors, hq, Nat.gcd_ne_zero_left hq, Nat.dvd_gcd_iff]
    rw [hdiv, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ∣ n <;> simp [hd, mu, ArithmeticFunction.intCoe_apply]
  let f : ArithmeticFunction ℝ :=
    ⟨fun q => (g * mu) q / (Nat.totient q : ℝ) ^ 2, by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨?_, ?_⟩
    · change (g * mu) 1 / (Nat.totient 1 : ℝ) ^ 2 = 1
      rw [(hg.mul hmu).map_one, Nat.totient_one, Nat.cast_one, one_pow, div_one]
    · intro a b hab
      change (g * mu) (a * b) / (Nat.totient (a * b) : ℝ) ^ 2 =
        ((g * mu) a / (Nat.totient a : ℝ) ^ 2) * ((g * mu) b / (Nat.totient b : ℝ) ^ 2)
      rw [(hg.mul hmu).2 hab, Nat.totient_mul hab, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  have hsum :
      (∑ q ∈ P.divisors, c q n / (Nat.totient q : ℝ) ^ 2) =
        ∏ p ∈ P.primeFactors,
          @ite ℝ (p ∣ n) (Classical.propDecidable _)
            (1 + 1 / ((p : ℝ) - 1)) (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    calc
      _ = ∑ q ∈ P.divisors, f q := Finset.sum_congr rfl fun q _ => by
        change _ = (g * mu) q / (Nat.totient q : ℝ) ^ 2
        rw [hc]
      _ = ∏ p ∈ P.primeFactors, (1 + f p) :=
        (hf.prodPrimeFactors_one_add_of_squarefree hSquarefree).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpPrime := Nat.prime_of_mem_primeFactors hp
        have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.totient_prime hpPrime, Nat.cast_sub hpPrime.one_le, Nat.cast_one]
        change 1 + (g * mu) p / (Nat.totient p : ℝ) ^ 2 = _
        rw [htot, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => g a * mu b),
          hpPrime.sum_divisors, Nat.div_one, Nat.div_self hpPrime.pos]
        have hgOne : g 1 = 1 := hg.map_one
        have hmuOne : mu 1 = 1 := hmu.map_one
        have hmuPrime : mu p = -1 := by simp [mu, ArithmeticFunction.moebius_apply_prime hpPrime]
        rw [hgOne, hmuOne, hmuPrime]
        by_cases hd : p ∣ n
        · have hpReal : (1 : ℝ) < p := by
            exact_mod_cast hpPrime.one_lt
          have hne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hpReal.ne'
          simp only [g, ArithmeticFunction.coe_mk, ite_eq_left hd, one_mul, mul_one]
          rw [← sub_eq_add_neg]
          congr 1
          rw [div_eq_div_iff (pow_ne_zero _ hne) hne, pow_two, one_mul]
        · simp [g, hd, sub_eq_add_neg, neg_div]
  refine ⟨hsum, fun hTwo hOdd => ?_⟩
  rw [hsum]
  have hmem : 2 ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hTwo, hP.ne'⟩
  apply Finset.prod_eq_zero hmem
  have htwo : (2 : ℝ) - 1 = 1 := sub_eq_iff_eq_add.mpr one_add_one_eq_two.symm
  simp [hOdd.not_two_dvd_nat, htwo]
