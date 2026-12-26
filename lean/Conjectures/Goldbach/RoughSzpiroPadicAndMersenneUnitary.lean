import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

private theorem roughMinBound (a b k : ℕ)
    (h : ¬ (2 * k + 2 ≤ a ∧ 3 * k + 3 ≤ b)) :
    min (3 * a) (2 * b) ≤ a + b + k := by
  have ha := min_le_left (3 * a) (2 * b)
  have hb := min_le_right (3 * a) (2 * b)
  have ht : min (3 * a) (2 * b) < 6 * (k + 1) := by omega
  have hw : 5 * min (3 * a) (2 * b) ≤ 6 * (a + b) := by omega
  omega

private theorem roughRadicalDvd (x y D N R : ℕ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hN : N ≠ 0) (hs : Squarefree R) (hR : R ∣ x ^ 3 * y ^ 2 * (1728 * D))
    (h2 : ¬ (2 ^ 8 ∣ x ∧ 2 ^ 11 ∣ y))
    (h3 : ¬ (3 ^ 5 ∣ x ∧ 3 ^ 9 ∣ y))
    (hmin : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p ^ 4 ∣ x ∧ p ^ 6 ∣ y))
    (hD : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ D → p ∣ N)
    (hboth : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ x → p ∣ y → p ^ 2 ∣ N) :
    Nat.gcd (x ^ 3) (y ^ 2) * R ∣ 432 * N * (x * y) := by
  have hx3 := pow_ne_zero 3 hx
  have hy2 := pow_ne_zero 2 hy
  have hg := (Nat.gcd_pos_of_pos_left (y ^ 2) (Nat.pos_of_ne_zero hx3)).ne'
  have hc : (432 : ℕ) ≠ 0 := by norm_num
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hg hs.ne_zero)
    (mul_ne_zero (mul_ne_zero hc hN) (mul_ne_zero hx hy))).mp
  intro p hp
  rw [Nat.factorization_mul hg hs.ne_zero, Nat.factorization_gcd hx3 hy2,
    Nat.factorization_mul (mul_ne_zero hc hN) (mul_ne_zero hx hy),
    Nat.factorization_mul hc hN, Nat.factorization_mul hx hy]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.inf_apply,
    Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]
  change min (3 * x.factorization p) (2 * y.factorization p) + R.factorization p ≤
    (432 : ℕ).factorization p + N.factorization p + (x.factorization p + y.factorization p)
  have hr := hs.natFactorization_le_one p
  by_cases hp2 : p = 2
  · subst p
    rw [hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hy] at h2
    have hc2 : 4 ≤ (432 : ℕ).factorization 2 :=
      (hp.pow_dvd_iff_le_factorization hc).mp (by norm_num)
    have hm := roughMinBound (x.factorization 2) (y.factorization 2) 3 (by omega)
    omega
  by_cases hp3 : p = 3
  · subst p
    rw [hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hy] at h3
    have hc3 : 3 ≤ (432 : ℕ).factorization 3 :=
      (hp.pow_dvd_iff_le_factorization hc).mp (by norm_num)
    have hm := roughMinBound (x.factorization 3) (y.factorization 3) 2 (by omega)
    omega
  have hp5 := hp.five_le_of_ne_two_of_ne_three hp2 hp3
  by_cases hxy : p ∣ x ∧ p ∣ y
  · have hn := (hp.pow_dvd_iff_le_factorization hN).mp (hboth p hp hp5 hxy.1 hxy.2)
    have hm := hmin p hp hp5
    rw [hp.pow_dvd_iff_le_factorization hx, hp.pow_dvd_iff_le_factorization hy] at hm
    have hb := roughMinBound (x.factorization p) (y.factorization p) 1 hm
    omega
  rw [hp.dvd_iff_one_le_factorization hx, hp.dvd_iff_one_le_factorization hy] at hxy
  have hm : min (3 * x.factorization p) (2 * y.factorization p) = 0 := by omega
  rw [hm, zero_add]
  by_cases hpr : p ∣ R
  · have hsome : p ∣ x ∨ p ∣ y ∨ p ∣ N := by
      rcases hp.dvd_mul.mp (hpr.trans hR) with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl (hp.dvd_of_dvd_pow h)
        · exact Or.inr (Or.inl (hp.dvd_of_dvd_pow h))
      rcases hp.dvd_mul.mp h with h | h
      · rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num] at h
        rcases hp.dvd_mul.mp h with h | h
        · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
          omega
        · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
          omega
      exact Or.inr (Or.inr (hD p hp hp5 h))
    rw [hp.dvd_iff_one_le_factorization hx, hp.dvd_iff_one_le_factorization hy,
      hp.dvd_iff_one_le_factorization hN] at hsome
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hpr]
  exact Nat.zero_le _

private theorem roughLiftSquare {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : d ≠ 0) (hord : d ∣ p - 1) (hbase : p ∣ 2 ^ d - 1)
    (hsq : p ^ 2 ∣ 2 ^ (p - 1) - 1) : p ^ 2 ∣ 2 ^ d - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hord
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hm, hz, mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hpm : ¬ p ∣ m := by
    intro h
    have hdiv : p ∣ p - 1 := hm.symm ▸ (h.trans (Nat.dvd_mul_left m d))
    have := Nat.le_of_dvd hpos hdiv
    omega
  have hpow : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd
  have hnp : ¬ p ∣ 2 ^ d := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_sub_iff_right hpow.le h).mp hbase)
  have hv := Nat.multiplicity_pow_sub_pow (hp.odd_of_ne_two hp2) hpow hbase hnp hm0
  simp only [one_pow, ← pow_mul, ← hm, Nat.multiplicity_eq_factorization hp,
    Nat.factorization_eq_zero_of_not_dvd hpm, add_zero] at hv
  have hbig : 1 < (2 : ℕ) ^ (p - 1) := one_lt_pow₀ (by decide) hpos.ne'
  rw [hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hbig), hv] at hsq
  exact (hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hpow)).mpr hsq

private theorem roughOddModulus {p : ℕ} (h : (2 : ZMod p) ≠ 0) : p ≠ 2 := by
  intro he
  have hd : p ∣ 2 := by rw [he]
  apply h
  simpa only [Nat.cast_two] using (ZMod.natCast_eq_zero_iff 2 p).mpr hd

theorem Conjectures.Goldbach.RoughSzpiroPadicAndMersenneUnitary : (by
  classical
  exact
    (∀ A B : ℕ, ¬ (4 ≤ A ∧ 6 ≤ B) →
      ((min (3 * A) (2 * B) : ℤ) - (A : ℤ) - (B : ℤ) ≤ 1) ∧
      (((min (3 * A) (2 * B) : ℤ) - (A : ℤ) - (B : ℤ) = 1) → 1 ≤ A ∧ 1 ≤ B)) ∧
    (∀ (c4 c6 Δ : ℤ) (N : ℕ),
      c4 ≠ 0 → c6 ≠ 0 → Δ ≠ 0 → 1 ≤ N →
      c4 ^ 3 - c6 ^ 2 = 1728 * Δ →
      ¬ (2 ^ 8 ∣ c4.natAbs ∧ 2 ^ 11 ∣ c6.natAbs) →
      ¬ (3 ^ 5 ∣ c4.natAbs ∧ 3 ^ 9 ∣ c6.natAbs) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ (p ^ 4 ∣ c4.natAbs ∧ p ^ 6 ∣ c6.natAbs)) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ Δ.natAbs → p ∣ N) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ c4.natAbs → p ∣ c6.natAbs → p ^ 2 ∣ N) →
      let g : ℕ := Nat.gcd (c4.natAbs ^ 3) (c6.natAbs ^ 2)
      let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
      let R : ℕ := rad ((c4.natAbs ^ 3 / g) * (c6.natAbs ^ 2 / g) * ((1728 * Δ.natAbs) / g))
      let H : ℕ := max (c4.natAbs ^ 3) (c6.natAbs ^ 2)
      (g * R) ^ 6 ≤ 432 ^ 6 * N ^ 6 * H ^ 5 ∧
      ((g * R : ℕ) : ℝ) ≤ 432 * (N : ℝ) * (H : ℝ) ^ ((5 : ℝ) / 6)) ∧
    (∀ (n p : ℕ), n.Prime → 5 ≤ n → p.Prime → p ∣ (2 ^ n - 1) →
      orderOf (2 : ZMod p) = n ∧
      (2 * n) ∣ (p - 1) ∧
      (¬ (p ^ 2 ∣ (2 ^ n - 1)) → ¬ (p ^ 2 ∣ (2 ^ (p - 1) - 1)))) ∧
    (∀ (k p : ℕ), 2 ≤ k →
      let n : ℕ := 2 ^ k
      p.Prime → p ∣ (2 ^ n + 1) →
      orderOf (2 : ZMod p) = 2 * n ∧
      (2 * n) ∣ (p - 1) ∧
      (¬ (p ^ 2 ∣ (2 ^ n + 1)) → ¬ (p ^ 2 ∣ (2 ^ (p - 1) - 1)))) ∧
    (∀ A : ℕ, 1 ≤ A →
      let radA : ℕ := ∏ p ∈ A.primeFactors, p
      let unitP : Finset ℕ := A.primeFactors.filter (fun p => ¬ (p ^ 2 ∣ A))
      0 ≤ Real.log (A : ℝ) - ∑ p ∈ unitP, Real.log (p : ℝ) ∧
      Real.log (A : ℝ) - ∑ p ∈ unitP, Real.log (p : ℝ) ≤
        2 * Real.log ((A : ℝ) / (radA : ℝ)))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B h
    have hm := roughMinBound A B 1 h
    omega
  · intro c4 c6 Δ N h4 h6 _ hN he h2 h3 hmin hD hboth g rad R H
    have hx := Int.natAbs_ne_zero.mpr h4
    have hy := Int.natAbs_ne_zero.mpr h6
    have hgx : g ∣ c4.natAbs ^ 3 := Nat.gcd_dvd_left _ _
    have hgy : g ∣ c6.natAbs ^ 2 := Nat.gcd_dvd_right _ _
    have hgD : g ∣ 1728 * Δ.natAbs := by
      have hi : (g : ℤ) ∣ 1728 * Δ := by
        rw [← he]
        apply dvd_sub
        · apply Int.dvd_natAbs.mp
          rw [Int.natAbs_pow]
          exact Int.natCast_dvd_natCast.mpr hgx
        · apply Int.dvd_natAbs.mp
          rw [Int.natAbs_pow]
          exact Int.natCast_dvd_natCast.mpr hgy
      have hn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hi)
      rw [Int.natAbs_mul] at hn
      exact hn
    have hs : Squarefree R := Nat.squarefree_prod_primeFactors _
    have hR : R ∣ c4.natAbs ^ 3 * c6.natAbs ^ 2 * (1728 * Δ.natAbs) := by
      apply dvd_trans (Nat.prod_primeFactors_dvd _)
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.div_dvd_of_dvd hgx)
        (Nat.div_dvd_of_dvd hgy)) (Nat.div_dvd_of_dvd hgD)
    have hd := roughRadicalDvd _ _ _ N R hx hy (by omega) hs hR h2 h3 hmin hD hboth
    have hle : g * R ≤ 432 * N * (c4.natAbs * c6.natAbs) :=
      Nat.le_of_dvd (by positivity) hd
    have hn : (g * R) ^ 6 ≤ 432 ^ 6 * N ^ 6 * H ^ 5 := by
      calc
        (g * R) ^ 6 ≤ (432 * N * (c4.natAbs * c6.natAbs)) ^ 6 :=
          Nat.pow_le_pow_left hle 6
        _ = 432 ^ 6 * N ^ 6 * ((c4.natAbs ^ 3) ^ 2 * (c6.natAbs ^ 2) ^ 3) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ 432 ^ 6 * N ^ 6 * H ^ 5 := by
          rw [show H ^ 5 = H ^ 2 * H ^ 3 from pow_add H 2 3]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (Nat.pow_le_pow_left (le_max_left _ _) 2)
            (Nat.pow_le_pow_left (le_max_right _ _) 3))
    refine ⟨hn, ?_⟩
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (6 : ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show (5 : ℝ) / 6 * ↑(6 : ℕ) = ↑(5 : ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hn
  · intro n p hn hn5 hp h
    letI : Fact p.Prime := ⟨hp⟩
    letI : Fact n.Prime := ⟨hn⟩
    have hle : 1 ≤ (2 : ℕ) ^ n := Nat.pow_pos (by decide)
    have hpow : (2 : ZMod p) ^ n = 1 := by
      have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_two, Nat.cast_one, sub_eq_zero] at hz
      exact hz
    have ht : (2 : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn.ne_zero] at hpow
      exact zero_ne_one hpow
    have hp2 := roughOddModulus ht
    have ho : orderOf (2 : ZMod p) = n := by
      apply orderOf_eq_prime hpow
      intro he
      have he' : (1 : ZMod p) + 1 = 0 + 1 := by rw [one_add_one_eq_two, he, zero_add]
      exact one_ne_zero (add_right_cancel he')
    have hnD : n ∣ p - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one ht
    have hco := (Nat.coprime_primes Nat.prime_two hn).mpr (by omega)
    refine ⟨ho, hco.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp (hp.even_sub_one hp2)) hnD, ?_⟩
    exact fun hns hsq => hns (roughLiftSquare hp hp2 hn.ne_zero hnD h hsq)
  · intro k p _ n hp h
    letI : Fact p.Prime := ⟨hp⟩
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hn : n ≠ 0 := pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)
    have hplus : (2 : ZMod p) ^ n + 1 = 0 := by
      have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at hz
      exact hz
    have ht : (2 : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hn, zero_add] at hplus
      exact one_ne_zero hplus
    have hp2 := roughOddModulus ht
    have hnot : (2 : ZMod p) ^ n ≠ 1 := by
      intro he
      rw [he, one_add_one_eq_two] at hplus
      exact ht hplus
    have hfin : (2 : ZMod p) ^ (2 ^ (k + 1) : ℕ) = 1 := by
      rw [pow_succ, pow_mul]
      change ((2 : ZMod p) ^ n) ^ 2 = 1
      rw [eq_neg_of_add_eq_zero_left hplus, neg_sq, one_pow]
    have ho : orderOf (2 : ZMod p) = 2 * n := by
      have he := orderOf_eq_prime_pow (p := 2) (n := k) (x := (2 : ZMod p)) hnot hfin
      rw [pow_succ, Nat.mul_comm] at he
      exact he
    have hdiv : 2 * n ∣ p - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one ht
    refine ⟨ho, hdiv, ?_⟩
    intro hns hsq
    have he : (2 : ℕ) ^ (2 * n) - 1 = (2 ^ n + 1) * (2 ^ n - 1) := by
      rw [Nat.mul_comm 2 n, pow_mul]
      simpa only [one_pow] using Nat.pow_two_sub_pow_two (2 ^ n) 1
    have hbase : p ∣ 2 ^ (2 * n) - 1 := by
      rw [he]
      exact h.trans (Nat.dvd_mul_right _ _)
    have hl := roughLiftSquare hp hp2 (mul_ne_zero (by decide) hn) hdiv hbase hsq
    rw [he] at hl
    have hminus : ¬ p ∣ 2 ^ n - 1 := by
      intro hd
      have hle : 1 ≤ (2 : ℕ) ^ n := Nat.pow_pos (by decide)
      have hd2 := Nat.dvd_sub h hd
      rw [show (2 : ℕ) ^ n + 1 - (2 ^ n - 1) = 2 by omega] at hd2
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hp.ne_one)
    exact hns (((hp.coprime_iff_not_dvd.mpr hminus).pow_left 2).dvd_of_dvd_mul_right hl)
  · intro A hA radA unitP
    have ha : A ≠ 0 := by omega
    have hp0 : ∀ p ∈ A.primeFactors, (p : ℝ) ≠ 0 :=
      fun _ hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hr0 : (radA : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.squarefree_prod_primeFactors A).ne_zero
    have hlog : Real.log (A : ℝ) =
        ∑ p ∈ A.primeFactors, (A.factorization p : ℝ) * Real.log (p : ℝ) := by
      have he := congrArg (fun t : ℕ => (t : ℝ)) (Nat.prod_primeFactors_pow_factorization ha)
      simp only [Nat.cast_prod, Nat.cast_pow] at he
      calc
        Real.log (A : ℝ) = Real.log (∏ p ∈ A.primeFactors, (p : ℝ) ^ A.factorization p) :=
          congrArg Real.log he
        _ = _ := by
          rw [Real.log_prod (fun p hp => pow_ne_zero _ (hp0 p hp))]
          simp only [Real.log_pow]
    have hrad : Real.log (radA : ℝ) = ∑ p ∈ A.primeFactors, Real.log (p : ℝ) := by
      unfold radA
      rw [Nat.cast_prod, Real.log_prod hp0]
    have hterm (p : ℕ) (hmem : p ∈ A.primeFactors) :
        0 ≤ (A.factorization p : ℝ) * Real.log (p : ℝ) -
          (if ¬ (p ^ 2 ∣ A) then Real.log (p : ℝ) else 0) ∧
        (A.factorization p : ℝ) * Real.log (p : ℝ) -
          (if ¬ (p ^ 2 ∣ A) then Real.log (p : ℝ) else 0) ≤
          2 * ((A.factorization p : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ)) := by
      have hp := Nat.prime_of_mem_primeFactors hmem
      have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      by_cases hd : p ^ 2 ∣ A
      · have he : (2 : ℝ) ≤ A.factorization p := by
          exact_mod_cast (hp.pow_dvd_iff_le_factorization ha).mp hd
        have hb := mul_le_mul_of_nonneg_right he hl
        rw [if_neg (not_not.mpr hd), sub_zero]
        exact ⟨mul_nonneg (by positivity) hl, by linarith only [hb]⟩
      · have he := hp.factorization_pos_of_dvd ha (Nat.dvd_of_mem_primeFactors hmem)
        have he1 : A.factorization p = 1 := by
          rw [hp.pow_dvd_iff_le_factorization ha] at hd
          omega
        rw [if_pos hd, he1, Nat.cast_one, one_mul, sub_self, mul_zero]
        exact ⟨le_rfl, le_rfl⟩
    rw [Real.log_div (Nat.cast_ne_zero.mpr ha) hr0, hlog, hrad]
    unfold unitP
    simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact ⟨Finset.sum_nonneg fun p hp => (hterm p hp).1,
      Finset.sum_le_sum fun p hp => (hterm p hp).2⟩
