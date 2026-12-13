import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries

open Finset UniqueFactorizationMonoid
open scoped BigOperators

namespace FixedEvenProgressionTailProof

noncomputable section

private def weight (k : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + k / (p : ℝ))

private lemma one_le_weight {k : ℝ} (hk : 0 ≤ k) (n : ℕ) : 1 ≤ weight k n := by
  apply Finset.one_le_prod₀
  intro p hp
  have : 0 ≤ k / (p : ℝ) := by positivity
  linarith

private lemma weight_nonneg {k : ℝ} (hk : 0 ≤ k) (n : ℕ) : 0 ≤ weight k n :=
  zero_le_one.trans (one_le_weight hk n)

private lemma weight_mul_le {k : ℝ} (hk : 0 ≤ k) {d r : ℕ} (_hd : d ≠ 0) (_hr : r ≠ 0) :
    weight k (d * r) ≤ weight k d * weight k r := by
  have he := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul d r
    (fun p => 1 + k / (p : ℝ))
  change weight k (d.gcd r) * weight k (d * r) = weight k d * weight k r at he
  rw [← he]
  exact le_mul_of_one_le_left (weight_nonneg hk _) (one_le_weight hk _)

private lemma weight_sq_le (n : ℕ) : weight 6 n ^ 2 ≤ weight 30 n := by
  rw [weight, weight, ← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun p hp => sq_nonneg _)
  intro p hp
  have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hi : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have hi' : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h)
  simp only [div_eq_mul_inv]
  nlinarith [mul_nonneg hi (sub_nonneg.mpr hi')]

private lemma totient_weight {q : ℕ} (hq : 0 < q) :
    ((q.totient : ℝ) ^ 2)⁻¹ ≤ weight 6 q * ((q : ℝ) ^ 2)⁻¹ := by
  have ht : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at h
    exact h
  have hpos (p : ℕ) (hp : p ∈ q.primeFactors) : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  rw [ht, mul_pow, mul_inv, ← Finset.prod_pow, ← Finset.prod_inv_distrib, mul_comm _ (∏ p ∈ q.primeFactors, ((1 - (p : ℝ)⁻¹)^2)⁻¹), weight]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Finset.prod_le_prod₀ (fun p hp => by positivity)
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [show 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p by field_simp,
    div_pow, inv_div, div_le_iff₀ (sq_pos_of_pos hp1)]
  field_simp
  have h := mul_nonneg (show 0 ≤ (p : ℝ) - 2 by linarith)
    (show 0 ≤ 4 * (p : ℝ) - 3 by linarith)
  nlinarith

private def coeff (k : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ArithmeticFunction.prodPrimeFactors (fun p => k / (p : ℝ)) n else 0

private lemma coeff_nonneg {k : ℝ} (hk : 0 ≤ k) (n : ℕ) : 0 ≤ coeff k n := by
  by_cases hn : Squarefree n
  · rw [coeff, ite_eq_left hn, ArithmeticFunction.prodPrimeFactors_apply hn.ne_zero]
    exact Finset.prod_nonneg fun p hp => by positivity
  · simp [coeff, hn]

private lemma weight_le_divisor_sum {k : ℝ} (hk : 0 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    weight k n ≤ ∑ d ∈ n.divisors, coeff k d := by
  rw [weight, ← Nat.primeFactors_radical n]
  have e := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors
    (fun p => k / (p : ℝ))).prodPrimeFactors_one_add_of_squarefree (squarefree_radical (a := n))
  calc
    _ = ∑ d ∈ (radical n).divisors, ArithmeticFunction.prodPrimeFactors
        (fun p => k / (p : ℝ)) d := by
      rw [← e]
      apply Finset.prod_congr rfl
      intro p hp
      rw [ArithmeticFunction.prodPrimeFactors_apply (Nat.prime_of_mem_primeFactors hp).ne_zero]
      simp [(Nat.prime_of_mem_primeFactors hp).primeFactors]
    _ = ∑ d ∈ (radical n).divisors, coeff k d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [coeff, ite_eq_left (squarefree_radical.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans radical_dvd_self, hn⟩
      · intro d _ _
        exact coeff_nonneg hk d

private lemma harmonic_bound (N : ℕ) :
    (∑ r ∈ Icc 1 N, (r : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa using h

private lemma inverse_square_sum {s : Finset ℕ} {k : ℕ}
    (hs : ∀ r ∈ s, k < r) :
    (∑ r ∈ s, ((r : ℝ) ^ 2)⁻¹) ≤ 2 / ((k : ℝ) + 1) := by
  refine le_trans ?_ (sum_Ioo_inv_sq_le (α := ℝ) k (s.sup id + 1))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    exact mem_Ioo.mpr ⟨hs r hr, Nat.lt_succ_of_le (Finset.le_sup (f := id) hr)⟩
  · intro r _ _
    positivity

private lemma coeff_mass {k : ℝ} (hk : 0 ≤ k) (N : ℕ) :
    (∑ d ∈ Icc 1 N, coeff k d / (d : ℝ)) ≤ Real.exp (2 * k) := by
  classical
  let P := (Icc 1 N).filter Nat.Prime
  let R := ∏ p ∈ P, p
  have hP p (hp : p ∈ P) : Nat.Prime p := (mem_filter.mp hp).2
  have hR : Squarefree R :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq))
      (fun p hp => (hP p hp).prime.squarefree)
  have hRP : R.primeFactors = P := Nat.primeFactors_prod hP
  let f := ArithmeticFunction.prodPrimeFactors (fun p => k / (p : ℝ)^2)
  have hf (d : ℕ) (hd : d ∈ R.divisors) : 0 ≤ f d := by
    rw [show f = ArithmeticFunction.prodPrimeFactors (fun p => k / (p : ℝ)^2) by rfl,
      ArithmeticFunction.prodPrimeFactors_apply (Nat.pos_of_mem_divisors hd).ne']
    exact Finset.prod_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ d ∈ R.divisors, f d := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Icc 1 N) (p := Squarefree)]
      have hz : ∑ d ∈ (Icc 1 N).filter (fun d => ¬Squarefree d), coeff k d / (d : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        simp [coeff, (mem_filter.mp hd).2]
      rw [hz, add_zero]
      have hsub : (Icc 1 N).filter Squarefree ⊆ R.divisors := by
        intro d hd
        obtain ⟨hd, hdS⟩ := mem_filter.mp hd
        apply Nat.mem_divisors.mpr
        refine ⟨?_, hR.ne_zero⟩
        rw [← Nat.prod_primeFactors_of_squarefree hdS]
        apply Finset.prod_dvd_prod_of_subset
        intro p hp
        have hpp := Nat.mem_primeFactors.mp hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.1.pos,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hpp.2.2) hpp.2.1).trans (mem_Icc.mp hd).2⟩, hpp.1⟩
      refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d hd _ => hf d hd))
      intro d hd
      have hdS := (mem_filter.mp hd).2
      have hd0 := hdS.ne_zero
      have he : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod]
        exact congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hdS).symm
      rw [coeff, ite_eq_left hdS, ArithmeticFunction.prodPrimeFactors_apply hd0,
        show f d = _ by exact ArithmeticFunction.prodPrimeFactors_apply hd0, he, ← Finset.prod_div_distrib]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro p hp
      rw [pow_two, div_div]
    _ ≤ Real.exp (2 * k) := by
      rw [← (ArithmeticFunction.IsMultiplicative.prodPrimeFactors
        (fun p => k / (p : ℝ)^2)).prodPrimeFactors_one_add_of_squarefree hR, hRP]
      calc
        _ ≤ ∏ p ∈ P, Real.exp (k * ((p : ℝ)^2)⁻¹) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            rw [ArithmeticFunction.prodPrimeFactors_apply (hP p hp).ne_zero]
            simp [(hP p hp).primeFactors]
            positivity
          · intro p hp
            rw [ArithmeticFunction.prodPrimeFactors_apply (hP p hp).ne_zero]
            simp only [(hP p hp).primeFactors, Finset.prod_singleton]
            simpa only [div_eq_mul_inv, add_comm] using Real.add_one_le_exp (k * ((p : ℝ)^2)⁻¹)
        _ ≤ _ := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_left
            (inverse_square_sum (s := P) (k := 0)
              (fun p hp => (hP p hp).pos)) hk
          simpa [mul_comm] using hm

private lemma sum_multiples_le {s t : Finset ℕ} {d : ℕ}
    {F G : ℕ → ℝ} (_hd : 0 < d)
    (ht : ∀ n ∈ s, d ∣ n → n / d ∈ t)
    (hle : ∀ n ∈ s, d ∣ n → F n ≤ G (n / d))
    (hg : ∀ r ∈ t, 0 ≤ G r) :
    (∑ n ∈ s.filter (fun n => d ∣ n), F n) ≤ ∑ r ∈ t, G r := by
  apply Finset.sum_le_sum_of_injOn (fun n => n / d)
  · intro i hi j hj hij
    have hi' := Nat.div_mul_cancel (mem_filter.mp hi).2
    have hj' := Nat.div_mul_cancel (mem_filter.mp hj).2
    rw [show i / d = j / d from hij] at hi'
    exact hi'.symm.trans hj'
  · intro r hr
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hr
    exact ht n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  · intro n hn
    exact hle n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  · intro r hr _
    exact hg r hr

private lemma quotient_mem {s : Finset ℕ} {N d n : ℕ} (hs : s ⊆ Icc 1 N)
    (hn : n ∈ s) (hd : d ∣ n) : n / d ∈ Icc 1 N := by
  have h := mem_Icc.mp (hs hn)
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd h.1
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h.1 hd) hd',
    (Nat.div_le_self _ _).trans h.2⟩

private lemma weight_sum_kernel {k B : ℝ} (hk : 0 ≤ k) {s : Finset ℕ}
    {N : ℕ} (hs : s ⊆ Icc 1 N) {F : ℕ → ℝ} (hF : ∀ n ∈ s, 0 ≤ F n)
    (hbase : ∀ d ∈ Icc 1 N,
      (∑ n ∈ s.filter (fun n => d ∣ n), F n) ≤ B / (d : ℝ))
    (hB : 0 ≤ B) :
    (∑ n ∈ s, weight k n * F n) ≤ Real.exp (2*k) * B := by
  classical
  calc
    _ ≤ ∑ n ∈ s, ∑ d ∈ n.divisors, coeff k d * F n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (weight_le_divisor_sum hk (Nat.ne_of_gt (mem_Icc.mp (hs hn)).1)) (hF n hn)
    _ = ∑ d ∈ Icc 1 N, coeff k d * (∑ n ∈ s.filter (fun n => d ∣ n), F n) := by
      have hdsub (n : ℕ) (hn : n ∈ s) :
          n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
        ext d
        have hn' := mem_Icc.mp (hs hn)
        simp only [Nat.mem_divisors, mem_filter, mem_Icc]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn'.1,
          (Nat.le_of_dvd hn'.1 h.1).trans hn'.2⟩, h.1⟩,
          fun h => ⟨h.2, Nat.ne_of_gt hn'.1⟩⟩
      calc
        _ = ∑ n ∈ s, ∑ d ∈ Icc 1 N, if d ∣ n then coeff k d * F n else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          rw [hdsub n hn, Finset.sum_filter]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d hd
          rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ d ∈ Icc 1 N, coeff k d * (B / (d : ℝ)) := by
      exact Finset.sum_le_sum fun d hd =>
        mul_le_mul_of_nonneg_left (hbase d hd) (coeff_nonneg hk d)
    _ = (∑ d ∈ Icc 1 N, coeff k d / (d : ℝ)) * B := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun d hd => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coeff_mass hk N) hB

private lemma weight_harmonic {k : ℝ} (hk : 0 ≤ k) {N : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Icc 1 N) :
    (∑ n ∈ s, weight k n / (n : ℝ)) ≤ Real.exp (2*k) * (1 + Real.log (N : ℝ)) := by
  simp only [div_eq_mul_inv]
  have hL : 0 ≤ 1 + Real.log (N : ℝ) := by
    by_cases hN : N = 0
    · simp [hN]
    have h : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
    linarith [Real.log_nonneg h]
  apply weight_sum_kernel hk hs (fun n _ => by positivity) _ hL
  intro d hd
  have hd' : 0 < d := (mem_Icc.mp hd).1
  calc
    _ ≤ ∑ r ∈ Icc 1 N, (d : ℝ)⁻¹ * (r : ℝ)⁻¹ := by
      apply sum_multiples_le hd' (fun n hn h => quotient_mem hs hn h)
      · intro n hn h
        have he : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (Nat.mul_comm d (n / d)).trans (Nat.div_mul_cancel h)
        rw [← mul_inv, he]
      · intro r _
        positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm (1 + Real.log (N : ℝ))]
      exact mul_le_mul_of_nonneg_left (harmonic_bound N) (by positivity)

private lemma weight_tail {g J : ℕ} (hg : 0 < g) (hJ : 0 < J)
    {s : Finset ℕ} (hs : ∀ r ∈ s, 0 < r ∧ J < g * r) :
    (∑ r ∈ s, weight 6 r / (r : ℝ)^2) ≤ Real.exp 12 * (2 * (g : ℝ) / (J : ℝ)) := by
  let N := s.sup id
  have hsub : s ⊆ Icc 1 N := fun r hr =>
    mem_Icc.mpr ⟨(hs r hr).1, Finset.le_sup (f := id) hr⟩
  simp only [div_eq_mul_inv]
  have hB : 0 ≤ 2 * (g : ℝ) * (J : ℝ)⁻¹ := by positivity
  have h := weight_sum_kernel (k := 6) (by norm_num) hsub
    (F := fun r => ((r : ℝ)^2)⁻¹) (fun r _ => by positivity) (B := _) ?_ hB
  · norm_num at h ⊢
    exact h
  · intro d hd
    have hd' : 0 < d := (mem_Icc.mp hd).1
    have hgd : 0 < g * d := Nat.mul_pos hg hd'
    let T := (Icc 1 N).filter (fun m => J / (g * d) < m)
    calc
      _ ≤ ∑ m ∈ T, ((d : ℝ)^2)⁻¹ * ((m : ℝ)^2)⁻¹ := by
        apply sum_multiples_le hd'
        · intro n hn h
          refine mem_filter.mpr ⟨quotient_mem hsub hn h, (Nat.div_lt_iff_lt_mul hgd).mpr ?_⟩
          have he := Nat.div_mul_cancel h
          calc
            J < g * n := (hs n hn).2
            _ = g * (n / d * d) := congrArg (g * ·) he.symm
            _ = (n / d) * (g * d) := by ac_rfl
        · intro n _ h
          have he : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast (Nat.mul_comm d (n / d)).trans (Nat.div_mul_cancel h)
          rw [← mul_inv, ← mul_pow, he]
        · intro m _
          positivity
      _ ≤ ((d : ℝ)^2)⁻¹ * (2 / (((J / (g * d) : ℕ) : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (inverse_square_sum (fun m hm => (mem_filter.mp hm).2)) (by positivity)
      _ ≤ _ := by
        have hquot : (J : ℝ) ≤ (g : ℝ) * (d : ℝ) * (((J / (g * d) : ℕ) : ℝ) + 1) := by
          have hnat := (Nat.div_lt_iff_lt_mul hgd).mp (Nat.lt_succ_self (J / (g*d)))
          exact_mod_cast (show J ≤ g*d*(J/(g*d)+1) by simpa [mul_comm] using hnat.le)
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd'
        have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
        have hQ : (0 : ℝ) < ((J / (g*d) : ℕ) : ℝ) + 1 := by positivity
        have e : (d : ℝ)^2 * (((J / (g*d) : ℕ) : ℝ) + 1) > 0 := by positivity
        rw [← div_eq_mul_inv (2 * (g : ℝ)), inv_mul_eq_div, div_div,
          div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right hquot hdR.le]

private lemma progression_count {H M D l : ℕ} (hl : 0 < l) (hLH : l ≤ H)
    (hc : l.Coprime D) :
    (((Icc 1 H).filter fun b => l ∣ M + b * D).card : ℝ) ≤
      2 * (H : ℝ) / (l : ℝ) := by
  let S := (Icc 1 H).filter fun b => l ∣ M + b * D
  have hcard : S.card ≤ H/l+1 := by
    rw [← Finset.card_range (H/l+1)]
    apply Finset.card_le_card_of_injOn (fun b : ℕ => b/l)
    · intro b hb
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hb).1).2))
    · intro i hi j hj hij
      have hmod : i ≡ j [MOD l] := by
        have ea : M + i * D ≡ 0 [MOD l] :=
          Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2
        have eb : M + j * D ≡ 0 [MOD l] :=
          Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2
        have em : i * D ≡ j * D [MOD l] :=
          (Nat.ModEq.refl M).add_left_cancel (ea.trans eb.symm)
        rcases le_total i j with h | h
        · apply (Nat.modEq_iff_dvd' h).mpr
          have e := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right D h)).mp em
          rw [← Nat.sub_mul] at e
          exact hc.dvd_of_dvd_mul_right e
        · apply Nat.ModEq.symm
          apply (Nat.modEq_iff_dvd' h).mpr
          have e := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right D h)).mp em.symm
          rw [← Nat.sub_mul] at e
          exact hc.dvd_of_dvd_mul_right e
      have ei := Nat.div_add_mod i l
      have ej := Nat.div_add_mod j l
      change i % l = j % l at hmod
      change i/l = j/l at hij
      rw [hmod, hij] at ei
      exact ei.symm.trans ej
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have h₁ : (1 : ℝ) ≤ (H : ℝ)/(l : ℝ) := by
    apply (le_div_iff₀ hlR).mpr
    simpa using (show (l : ℝ) ≤ H by exact_mod_cast hLH)
  calc
    (S.card : ℝ) ≤ ((H/l : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ (H : ℝ)/(l : ℝ) + 1 := add_le_add_left Nat.cast_div_le _
    _ ≤ _ := by rw [mul_div_assoc]; linarith

private lemma progression_moment {N H M D : ℕ} (hN : N ^ 2 ≤ H)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 N) (hc : ∀ d ∈ s, d.Coprime D)
    (v : ℕ → ℝ) (hv : ∀ d ∈ s, 0 ≤ v d) :
    (∑ b ∈ Icc 1 H, (∑ d ∈ s.filter (fun d => d ∣ M + b*D), v d)^2) ≤
      2 * (H : ℝ) * ∑ g ∈ Icc 1 N, (g : ℝ) *
        (∑ d ∈ s.filter (fun d => g ∣ d), v d / (d : ℝ))^2 := by
  classical
  let hit (b d : ℕ) := if d ∣ M + b*D then v d else 0
  have hpair (d e : ℕ) (hd : d ∈ s) (he : e ∈ s) :
      (∑ b ∈ Icc 1 H, hit b d * hit b e) ≤
        2 * (H : ℝ) * (v d / (d : ℝ) * (v e / (e : ℝ))) *
          (∑ g ∈ (Icc 1 N).filter (fun g => g ∣ d ∧ g ∣ e), (g : ℝ)) := by
    let l := d.lcm e
    have hd' := mem_Icc.mp (hs hd)
    have he' := mem_Icc.mp (hs he)
    have hl : 0 < l := Nat.lcm_pos hd'.1 he'.1
    have hlH : l ≤ H := (Nat.lcm_le_mul hd'.1 he'.1).trans
      ((Nat.mul_le_mul hd'.2 he'.2).trans (by simpa [pow_two] using hN))
    have hlD : l.Coprime D :=
      Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul d e) ((hc d hd).mul_left (hc e he))
    have hhit :
        (∑ b ∈ Icc 1 H, hit b d * hit b e) =
          (((Icc 1 H).filter fun b => l ∣ M+b*D).card : ℝ) * (v d * v e) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases h₁ : d ∣ M+b*D <;> by_cases h₂ : e ∣ M+b*D <;>
        simp [hit, l, Nat.lcm_dvd_iff, h₁, h₂]
    rw [hhit]
    have hgmem : d.gcd e ∈ (Icc 1 N).filter (fun g => g ∣ d ∧ g ∣ e) :=
      mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.gcd_pos_of_pos_left _ hd'.1, (Nat.gcd_le_left _ hd'.1).trans hd'.2⟩,
        Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    have hg := Finset.single_le_sum (f := fun g : ℕ => (g : ℝ))
      (fun g _ => by positivity) hgmem
    calc
      _ ≤ (2 * (H : ℝ) / (l : ℝ)) * (v d * v e) :=
        mul_le_mul_of_nonneg_right (progression_count hl hlH hlD) (mul_nonneg (hv d hd) (hv e he))
      _ = 2 * (H : ℝ) * (v d / (d : ℝ) * (v e / (e : ℝ))) * (d.gcd e : ℝ) := by
        have hde : (l : ℝ) * (d.gcd e : ℝ) = (d : ℝ) * (e : ℝ) := by
          exact_mod_cast Nat.lcm_mul_gcd d e
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd'.1
        have heR : (0 : ℝ) < e := by exact_mod_cast he'.1
        have hlR : (0 : ℝ) < l := by exact_mod_cast hl
        have hi : (1 : ℝ) / (l : ℝ) = (d.gcd e : ℝ) / ((d : ℝ) * (e : ℝ)) := by
          apply (div_eq_div_iff hlR.ne' (mul_pos hdR heR).ne').mpr
          rw [one_mul, mul_comm (d.gcd e : ℝ), hde]
        calc
          _ = (2 * (H : ℝ) * (v d * v e)) * (1 / (l : ℝ)) := by ring
          _ = _ := by rw [hi]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg
        (by have := hv d hd; have := hv e he; positivity)
  calc
    _ = ∑ d ∈ s, ∑ e ∈ s, ∑ b ∈ Icc 1 H, hit b d * hit b e := by
      simp only [Finset.sum_filter, ← show ∀ b d, hit b d =
        (if d ∣ M + b*D then v d else 0) from fun _ _ => rfl, pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := Icc 1 H) (t := s)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
      simp only [mul_comm (hit _ _) (hit _ d)]
    _ ≤ ∑ d ∈ s, ∑ e ∈ s,
        2 * (H : ℝ) * (v d / (d : ℝ) * (v e / (e : ℝ))) *
          (∑ g ∈ (Icc 1 N).filter (fun g => g ∣ d ∧ g ∣ e), (g : ℝ)) :=
      Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hpair d e hd he
    _ = _ := by
      simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, pow_two]
      -- Move the two divisor sums inside the sum over their common divisors.
      rw [show (∑ d ∈ s, ∑ e ∈ s, ∑ g ∈ Icc 1 N,
          2 * (H : ℝ) * (v d / (d : ℝ) * (v e / (e : ℝ))) *
            (if g ∣ d ∧ g ∣ e then (g : ℝ) else 0)) =
          ∑ g ∈ Icc 1 N, ∑ d ∈ s, ∑ e ∈ s,
          2 * (H : ℝ) * (v d / (d : ℝ) * (v e / (e : ℝ))) *
            (if g ∣ d ∧ g ∣ e then (g : ℝ) else 0) by
        calc
          _ = ∑ d ∈ s, ∑ g ∈ Icc 1 N, ∑ e ∈ s, _ := by
            exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = _ := Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g hg
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      by_cases h₁ : g ∣ d <;> by_cases h₂ : g ∣ e <;> simp [h₁, h₂]
      ring

private lemma weighted_multiples_harmonic {s : Finset ℕ} {N g : ℕ} (hs : s ⊆ Icc 1 N)
    (hg : 0 < g) :
    (∑ d ∈ s.filter (fun d => g ∣ d), weight 6 d / (d : ℝ)) ≤
      weight 6 g / (g : ℝ) * (Real.exp 12 * (1 + Real.log (N : ℝ))) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  calc
    _ ≤ ∑ r ∈ Icc 1 N, weight 6 g / (g : ℝ) * (weight 6 r / (r : ℝ)) := by
      apply sum_multiples_le hg (fun n hn h => quotient_mem hs hn h)
      · intro n hn h
        have hr : 0 < n / g := (mem_Icc.mp (quotient_mem hs hn h)).1
        have he : g * (n / g) = n := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel h)
        have hw := weight_mul_le (by norm_num : (0 : ℝ) ≤ 6) hg.ne' hr.ne'
        rw [he] at hw
        calc
          _ ≤ weight 6 g * weight 6 (n/g) / (n : ℝ) :=
            div_le_div_of_nonneg_right hw (by positivity)
          _ = _ := by rw [← mul_div_mul_comm, ← Nat.cast_mul, he]
      · intro r _
        exact mul_nonneg (div_nonneg (weight_nonneg (by norm_num) _) hgR.le)
          (div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (weight_nonneg (by norm_num) _) hgR.le)
      simpa only [show (2 * 6 : ℝ) = 12 by norm_num] using
        (weight_harmonic (k := 6) (by norm_num) (s := Icc 1 N) Subset.rfl)

private lemma weighted_multiples_tail {s : Finset ℕ} {J g : ℕ}
    (hs : ∀ d ∈ s, J < d) (hJ : 0 < J) (hg : 0 < g) :
    (∑ d ∈ s.filter (fun d => g ∣ d), weight 6 d / (d : ℝ)^2) ≤
      (2 * Real.exp 12) * weight 6 g / ((g : ℝ) * (J : ℝ)) := by
  let t := (s.filter (fun d => g ∣ d)).image (fun d => d/g)
  have ht (r : ℕ) (hr : r ∈ t) : 0 < r ∧ J < g*r := by
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hr
    have hv := (mem_filter.mp hd).2
    have hd' := hJ.trans (hs d (mem_filter.mp hd).1)
    refine ⟨Nat.div_pos (Nat.le_of_dvd hd' hv) hg, ?_⟩
    simpa only [Nat.mul_comm g, Nat.div_mul_cancel hv] using hs d (mem_filter.mp hd).1
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  calc
    _ ≤ ∑ r ∈ t, (weight 6 g / (g : ℝ)^2) * (weight 6 r / (r : ℝ)^2) := by
      apply sum_multiples_le hg
      · intro n hn h
        exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,h⟩,rfl⟩
      · intro n hn h
        have hr := (ht (n/g) (mem_image.mpr ⟨n, mem_filter.mpr ⟨hn,h⟩,rfl⟩)).1
        have he : g * (n/g) = n := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel h)
        have hw := weight_mul_le (by norm_num : (0 : ℝ) ≤ 6) hg.ne' hr.ne'
        rw [he] at hw
        calc
          _ ≤ weight 6 g * weight 6 (n/g) / (n : ℝ)^2 :=
            div_le_div_of_nonneg_right hw (by positivity)
          _ = _ := by rw [← mul_div_mul_comm, ← mul_pow, ← Nat.cast_mul, he]
      · intro r _
        exact mul_nonneg (div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
          (div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
    _ ≤ (weight 6 g / (g : ℝ)^2) * (Real.exp 12 * (2 * (g : ℝ) / (J : ℝ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (weight_tail hg hJ ht)
        (div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
    _ = _ := by field_simp

private lemma weight_sq_harmonic (N : ℕ) :
    (∑ g ∈ Icc 1 N, weight 6 g ^ 2 / (g : ℝ)) ≤
      Real.exp 60 * (1 + Real.log (N : ℝ)) := by
  refine le_trans (Finset.sum_le_sum fun g hg =>
    div_le_div_of_nonneg_right (weight_sq_le g) (by positivity)) ?_
  simpa only [show (2 * 30 : ℝ) = 60 by norm_num] using
    (weight_harmonic (k := 30) (by norm_num) (s := Icc 1 N) Subset.rfl)

private lemma ramanujan_abs_le {q n : ℕ} :
    |∑ d ∈ q.divisors.filter (fun d => d ∣ n),
        (d : ℝ) * (ArithmeticFunction.moebius (q/d) : ℝ)| ≤
      ∑ d ∈ q.divisors.filter (fun d => d ∣ n), (d : ℝ) := by
  calc
    _ ≤ ∑ d ∈ q.divisors.filter (fun d => d ∣ n),
        |(d : ℝ) * (ArithmeticFunction.moebius (q/d) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul, Nat.abs_cast]
      calc
        _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q/d))) (by positivity)
        _ = _ := mul_one _

private lemma dual_divisor_sum {S T : Finset ℕ} {F : ℕ → ℕ → ℝ} :
    (∑ q ∈ S, ∑ d ∈ T.filter (fun d => d ∣ q), F d q) =
      ∑ d ∈ T, ∑ q ∈ S.filter (fun q => d ∣ q), F d q := by
  simp only [Finset.sum_filter]
  exact Finset.sum_comm

private def divisorWeight (D n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => d.Coprime D

private lemma divisorWeight_sub {D n : ℕ} : divisorWeight D n ⊆ Icc 1 n := by
  intro d hd
  have hm := (mem_filter.mp hd).1
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2) (Nat.mem_divisors.mp hm).1⟩

private lemma partial_tail {D J n : ℕ} (hJ : 0 < J) (hn : 0 < n)
    (S : Finset ℕ) :
    (∑ q ∈ S, if J < q ∧ q.Coprime D ∧ Squarefree q then
      |∑ d ∈ q.divisors.filter (fun d => d ∣ n),
        (d : ℝ) * (ArithmeticFunction.moebius (q/d) : ℝ)| / (q.totient : ℝ)^2 else 0)
      ≤ (4 * Real.exp 12) *
        ∑ d ∈ divisorWeight D n, weight 6 d / (max d J : ℕ) := by
  classical
  let S' := S.filter (fun q => J < q ∧ q.Coprime D ∧ Squarefree q)
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ q ∈ S', ∑ d ∈ (divisorWeight D n).filter (fun d => d ∣ q),
        (d : ℝ) * (weight 6 q / (q : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq' := (mem_filter.mp hq).2
      have hq0 := hJ.trans hq'.1
      have hset : q.divisors.filter (fun d => d ∣ n) =
          (divisorWeight D n).filter (fun d => d ∣ q) := by
        ext d
        simp only [divisorWeight, mem_filter, Nat.mem_divisors]
        exact ⟨fun h => ⟨⟨⟨h.2, hn.ne'⟩,
          Nat.Coprime.coprime_dvd_left h.1.1 hq'.2.1⟩, h.1.1⟩,
          fun h => ⟨⟨h.2,hq0.ne'⟩, h.1.1.1⟩⟩
      calc
        _ ≤ (∑ d ∈ q.divisors.filter (fun d => d ∣ n), (d : ℝ)) / (q.totient : ℝ)^2 :=
          div_le_div_of_nonneg_right ramanujan_abs_le (by positivity)
        _ ≤ _ := by
          rw [hset, ← Finset.sum_mul]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (totient_weight hq0) (by positivity)
    _ = ∑ d ∈ divisorWeight D n, (d : ℝ) *
        (∑ q ∈ S'.filter (fun q => d ∣ q), weight 6 q / (q : ℝ)^2) := by
      rw [dual_divisor_sum]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      have hd' := (mem_Icc.mp (divisorWeight_sub hd)).1
      by_cases hdj : d ≤ J
      · rw [max_eq_right hdj]
        have hh := weighted_multiples_tail (s := S') (fun q hq => (mem_filter.mp hq).2.1) hJ hd'
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd'
        have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
        calc
          _ ≤ (d : ℝ) * ((2 * Real.exp 12) * weight 6 d / ((d : ℝ) * (J : ℝ))) :=
            mul_le_mul_of_nonneg_left hh hdR.le
          _ = (2 * Real.exp 12) * (weight 6 d / (J : ℝ)) := by field_simp
          _ ≤ _ := by
            have h : 0 ≤ weight 6 d := weight_nonneg (by norm_num) _
            gcongr
            linarith [Real.exp_pos 12]
      · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hdj))]
        have hs' (q : ℕ) (hq : q ∈ S'.filter (fun q => d ∣ q)) :
            0 < q / d ∧ 0 < q := by
          have hq' := hJ.trans (mem_filter.mp (mem_filter.mp hq).1).2.1
          exact ⟨Nat.div_pos (Nat.le_of_dvd hq' (mem_filter.mp hq).2) hd', hq'⟩
        -- All positive multiples of d also lie beyond d - 1.
        have hb : (∑ q ∈ S'.filter (fun q => d ∣ q), weight 6 q / (q : ℝ)^2)
            ≤ (4 * Real.exp 12) * weight 6 d / (d : ℝ)^2 := by
          let t := (S'.filter (fun q => d ∣ q)).image (fun q => q/d)
          have ht (r : ℕ) (hr : r ∈ t) : 0 < r := by
            obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (hs' q hq).1
          calc
            _ ≤ ∑ r ∈ t, (weight 6 d / (d : ℝ)^2) * (weight 6 r / (r : ℝ)^2) := by
              apply sum_multiples_le hd'
              · intro q hq h
                exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,h⟩,rfl⟩
              · intro q hq h
                have hr := (hs' q (mem_filter.mpr ⟨hq,h⟩)).1
                have he : d * (q/d) = q := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel h)
                have hw := weight_mul_le (by norm_num : (0 : ℝ) ≤ 6) (Nat.ne_of_gt hd') hr.ne'
                rw [he] at hw
                calc
                  _ ≤ weight 6 d * weight 6 (q/d) / (q : ℝ)^2 :=
                    div_le_div_of_nonneg_right hw (by positivity)
                  _ = _ := by rw [← mul_div_mul_comm, ← mul_pow, ← Nat.cast_mul, he]
              · intro r _
                exact mul_nonneg (div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
                  (div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
            _ ≤ _ := by
              rw [← Finset.mul_sum]
              have h := weight_tail (g := 2) (J := 1) (by decide) (by decide)
                (s := t) (fun r hr => ⟨ht r hr, by have := ht r hr; omega⟩)
              calc
                _ ≤ (weight 6 d / (d : ℝ)^2) * (Real.exp 12 * (2 * (2 : ℝ) / 1)) :=
                  mul_le_mul_of_nonneg_left (by exact_mod_cast h)
                    (div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
                _ = _ := by ring
        exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd'
          field_simp)

private lemma factor_in_window {J : ℕ} (hJ : 0 < J) {d : ℕ} (hd : 0 < d)
    (hjd : J < d) :
    (∃ r : ℕ, r ∣ d ∧ J < r ∧ r ≤ J^2) ∨
      ∃ p : ℕ, p ∈ d.primeFactors ∧ J^2 < p := by
  by_cases hb : ∃ p : ℕ, p ∈ d.primeFactors ∧ J^2 < p
  · exact Or.inr hb
  left
  have key (m : ℕ) (hm : m ∣ d) (hjm : J < m) :
      ∃ r : ℕ, r ∣ m ∧ J < r ∧ r ≤ J^2 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm1 : 1 < m := lt_of_le_of_lt hJ hjm
      let p := m.minFac
      have hp := Nat.minFac_prime (by omega : m ≠ 1)
      have hpm : p ∣ m := Nat.minFac_dvd _
      have hpJ : p ≤ J^2 := by
        by_contra! hn
        exact hb ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm.trans hm, hd.ne'⟩, hn⟩
      by_cases hpj : J < p
      · exact ⟨p,hpm,hpj,hpJ⟩
      let t := m / p
      have he : t * p = m := Nat.div_mul_cancel hpm
      have ht : t < m := Nat.div_lt_self (by omega) hp.one_lt
      by_cases htj : J < t
      · obtain ⟨r,hr,hrJ,hrJ'⟩ := ih t ht (dvd_trans (Dvd.intro p he) hm) htj
        exact ⟨r,hr.trans (Dvd.intro p he),hrJ,hrJ'⟩
      · exact ⟨m,dvd_rfl,hjm,by
          rw [← he,pow_two]
          exact Nat.mul_le_mul (Nat.le_of_not_gt htj) (Nat.le_of_not_gt hpj)⟩
  exact key d dvd_rfl hjd

private def smallSet (D J : ℕ) : Finset ℕ := (Icc 1 J).filter fun d => d.Coprime D
private def mediumSet (D J : ℕ) : Finset ℕ := (Ioc J (J^2)).filter fun d => d.Coprime D
private def largeSet (D J n : ℕ) : Finset ℕ :=
  (divisorWeight D n).filter fun d => J < d ∧ ¬ ∃ r ∈ mediumSet D J, r ∣ d

private def smallSum (D J n : ℕ) : ℝ :=
  ∑ d ∈ (smallSet D J).filter (fun d => d ∣ n), weight 6 d
private def mediumSum (D J n : ℕ) : ℝ :=
  ∑ d ∈ (mediumSet D J).filter (fun d => d ∣ n), weight 6 d / (d : ℝ)
private def largeSum (D J n : ℕ) : ℝ :=
  ∑ d ∈ largeSet D J n, weight 6 d / (d : ℝ)

private lemma divisor_split {D J n : ℕ} (hn : 0 < n) :
    (∑ d ∈ divisorWeight D n, weight 6 d / (max d J : ℕ)) ≤
      smallSum D J n / (J : ℝ) +
      (Real.exp 12 * (1 + Real.log (n : ℝ))) * mediumSum D J n + largeSum D J n := by
  classical
  let S := divisorWeight D n
  let U := mediumSet D J
  let F (d : ℕ) := weight 6 d / (d : ℝ)
  have hf d : 0 ≤ F d := div_nonneg (weight_nonneg (by norm_num) _) (by positivity)
  have hsmall : S.filter (fun d => d ≤ J) = (smallSet D J).filter (fun d => d ∣ n) := by
    ext d
    simp only [S, divisorWeight, smallSet, mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,hc⟩,hJ⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,hJ⟩,hc⟩,h.1⟩
    · rintro ⟨⟨⟨_,hJ⟩,hc⟩,h⟩
      exact ⟨⟨⟨h,hn.ne'⟩,hc⟩,hJ⟩
  let T := (S.filter (fun d => J < d)).filter (fun d => ∃ r ∈ U, r ∣ d)
  let R := U.filter (fun r => r ∣ n)
  have hcover (d : ℕ) (hd : d ∈ T) : ∃ r ∈ R, r ∣ d := by
    obtain ⟨r,hr,hrd⟩ := (mem_filter.mp hd).2
    exact ⟨r,mem_filter.mpr ⟨hr,hrd.trans
      (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1).1⟩,hrd⟩
  have hmid : (∑ d ∈ T, F d) ≤
      (Real.exp 12 * (1 + Real.log (n : ℝ))) * mediumSum D J n := by
    calc
      _ ≤ ∑ d ∈ T, ∑ r ∈ R.filter (fun r => r ∣ d), F d := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨r,hr,hrd⟩ := hcover d hd
        exact Finset.single_le_sum (fun _ _ => hf d) (mem_filter.mpr ⟨hr,hrd⟩)
      _ = ∑ r ∈ R, ∑ d ∈ T.filter (fun d => r ∣ d), F d := dual_divisor_sum
      _ ≤ ∑ r ∈ R, (F r) * (Real.exp 12 * (1 + Real.log (n : ℝ))) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr' : 0 < r := by
          have := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
          omega
        exact weighted_multiples_harmonic
          (fun _ hd => divisorWeight_sub (mem_filter.mp (mem_filter.mp hd).1).1) hr'
      _ = _ := by
        rw [← Finset.sum_mul, mul_comm]
        rfl
  have htop : S.filter (fun d => ¬ d ≤ J) = S.filter (fun d => J < d) := by
    ext d
    simp
  rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := fun d => d ≤ J), htop]
  have hlow : (∑ d ∈ S.filter (fun d => d ≤ J), weight 6 d / (max d J : ℕ)) =
      smallSum D J n / (J : ℝ) := by
    rw [smallSum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr hsmall
    intro d hd
    have hd' : d ∈ S.filter (fun d => d ≤ J) := hsmall.symm ▸ hd
    rw [max_eq_right (mem_filter.mp hd').2, div_eq_mul_inv]
  rw [hlow]
  rw [add_assoc]
  apply add_le_add_right
  calc
    _ = ∑ d ∈ S.filter (fun d => J < d), F d := by
      exact Finset.sum_congr rfl fun d hd => by rw [max_eq_left (mem_filter.mp hd).2.le]
    _ = (∑ d ∈ T, F d) + largeSum D J n := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := S.filter (fun d => J < d))
        (p := fun d => ∃ r ∈ U, r ∣ d)]
      unfold largeSum
      congr 1
      congr 1
      ext d
      simp [largeSet, S, U, and_assoc]
    _ ≤ _ := add_le_add_left hmid _

private lemma prime_count {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hp : 2 ^ n.primeFactors.card ≤ n := by
    calc
      _ = ∏ p ∈ n.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ _ := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hpR : (2 : ℝ) ^ n.primeFactors.card ≤ n := by exact_mod_cast hp
  have hlog := Real.log_le_log (by positivity) hpR
  rw [Real.log_pow] at hlog
  have h2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ n.primeFactors.card by positivity)]

private lemma large_bounds {D J n : ℕ} (hn : 0 < n) (hJ : 0 < J) :
    0 ≤ largeSum D J n ∧
    largeSum D J n ≤ Real.exp 12 * (1 + Real.log (n : ℝ)) ∧
    largeSum D J n ≤ Real.exp 12 * (1 + Real.log (n : ℝ)) *
      (8 * Real.log (n : ℝ) / (J : ℝ)^2) := by
  classical
  let T := largeSet D J n
  let P := n.primeFactors.filter (fun p => J^2 < p)
  let F (d : ℕ) := weight 6 d / (d : ℝ)
  have hf d : 0 ≤ F d := div_nonneg (weight_nonneg (by norm_num) _) (by positivity)
  have hsub : T ⊆ Icc 1 n := fun d hd => divisorWeight_sub (mem_filter.mp hd).1
  have hC : 0 ≤ Real.exp 12 * (1 + Real.log (n : ℝ)) := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := Real.log_nonneg hnR
    positivity
  refine ⟨Finset.sum_nonneg (fun d _ => hf d), ?_, ?_⟩
  · change (∑ d ∈ T, F d) ≤ _
    simpa only [F, show (2 * 6 : ℝ) = 12 by norm_num] using
      weight_harmonic (k := 6) (by norm_num) hsub
  have hcover (d : ℕ) (hd : d ∈ T) : ∃ p ∈ P, p ∣ d := by
    obtain ⟨hD, hdJ, hdU⟩ := mem_filter.mp hd
    obtain ⟨hdN, hdC⟩ := mem_filter.mp hD
    rcases factor_in_window hJ (Nat.pos_of_mem_divisors hdN) hdJ with ⟨r,hr,hrj,hrj'⟩ | ⟨p,hp,hpJ⟩
    · exact False.elim (hdU ⟨r,mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hrj,hrj'⟩, Nat.Coprime.coprime_dvd_left hr hdC⟩,hr⟩)
    · have hpd := Nat.mem_primeFactors.mp hp
      exact ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hpd.1, hpd.2.1.trans (Nat.mem_divisors.mp hdN).1, hn.ne'⟩,hpJ⟩,hpd.2.1⟩
  have hP (p : ℕ) (hp : p ∈ P) : F p ≤ 4 / (J : ℝ)^2 := by
    have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hpJ : (J : ℝ)^2 ≤ p := by exact_mod_cast (mem_filter.mp hp).2.le
    have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
    have hp0 : (0 : ℝ) < p := by linarith
    have hw : weight 6 p ≤ 4 := by
      rw [weight, hpp.primeFactors, Finset.prod_singleton]
      have h := (div_le_iff₀ hp0).mpr (show (6 : ℝ) ≤ 3 * p by linarith)
      linarith
    exact (div_le_div_of_nonneg_right hw hp0.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpJ)
  calc
    largeSum D J n ≤ ∑ d ∈ T, ∑ p ∈ P.filter (fun p => p ∣ d), F d := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨p,hp,hpd⟩ := hcover d hd
      exact Finset.single_le_sum (fun _ _ => hf d) (mem_filter.mpr ⟨hp,hpd⟩)
    _ = ∑ p ∈ P, ∑ d ∈ T.filter (fun d => p ∣ d), F d := dual_divisor_sum
    _ ≤ ∑ p ∈ P, F p * (Real.exp 12 * (1 + Real.log (n : ℝ))) := by
      apply Finset.sum_le_sum
      intro p hp
      exact weighted_multiples_harmonic hsub (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    _ ≤ ∑ p ∈ P, (4 / (J : ℝ)^2) * (Real.exp 12 * (1 + Real.log (n : ℝ))) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hP p hp) hC
    _ = (Real.exp 12 * (1 + Real.log (n : ℝ))) *
        (4 / (J : ℝ)^2 * (P.card : ℝ)) := by simp; ring
    _ ≤ _ := by
      have hcard : (P.card : ℝ) ≤ n.primeFactors.card := by
        exact_mod_cast Finset.card_filter_le _ _
      rw [show (8 * Real.log (n : ℝ) / (J : ℝ)^2) =
        4 / (J : ℝ)^2 * (2 * Real.log (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hcard.trans (prime_count hn)) (by positivity)) hC

private lemma small_moment {D J H M : ℕ} (h : J^2 ≤ H) :
    (∑ b ∈ Icc 1 H, smallSum D J (M+b*D)^2) ≤
      2 * (H : ℝ) * (Real.exp 12)^2 * Real.exp 60 * (1 + Real.log (J : ℝ))^3 := by
  have h0 : 0 ≤ 1 + Real.log (J : ℝ) := by
    by_cases hJ : J = 0
    · simp [hJ]
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast Nat.pos_of_ne_zero hJ
    linarith [Real.log_nonneg hJ']
  have hmain := progression_moment (D := D) (M := M) h (smallSet D J)
    (fun _ hd => (mem_filter.mp hd).1) (fun _ hd => (mem_filter.mp hd).2)
    (weight 6) (fun d _ => weight_nonneg (by norm_num) d)
  refine hmain.trans ?_
  calc
    _ ≤ 2 * (H : ℝ) * ∑ g ∈ Icc 1 J,
        (Real.exp 12 * (1 + Real.log (J : ℝ)))^2 * (weight 6 g ^ 2 / (g : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro g hg
      have hg' : 0 < g := (mem_Icc.mp hg).1
      have hgR : (0 : ℝ) < g := by exact_mod_cast hg'
      have hb := weighted_multiples_harmonic (s := smallSet D J)
        (fun _ hd => (mem_filter.mp hd).1) hg'
      have ha : 0 ≤ ∑ d ∈ (smallSet D J).filter (fun d => g ∣ d), weight 6 d / (d : ℝ) :=
        Finset.sum_nonneg fun d _ => div_nonneg (weight_nonneg (by norm_num) d) (by positivity)
      calc
        _ ≤ (g : ℝ) * (weight 6 g / (g : ℝ) *
          (Real.exp 12 * (1 + Real.log (J : ℝ))))^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb 2) hgR.le
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ 2 * (H : ℝ) * ((Real.exp 12 * (1 + Real.log (J : ℝ)))^2 *
            (Real.exp 60 * (1 + Real.log (J : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (weight_sq_harmonic J) (by positivity)) (by positivity)
        _ = _ := by ring

private lemma medium_moment {D J H M : ℕ} (hJ : 0 < J) (h : J^4 ≤ H) :
    (∑ b ∈ Icc 1 H, mediumSum D J (M+b*D)^2) ≤
      8 * (H : ℝ) * (Real.exp 12)^2 * Real.exp 60 *
        (1 + Real.log ((J^2 : ℕ) : ℝ)) / (J : ℝ)^2 := by
  have hNN : (J^2)^2 ≤ H := by simpa [← pow_mul] using h
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hms (d : ℕ) (hd : d ∈ mediumSet D J) := mem_Ioc.mp (mem_filter.mp hd).1
  have hmain := progression_moment (D := D) (M := M) hNN (mediumSet D J)
    (fun d hd => mem_Icc.mpr ⟨(hJ.trans (hms d hd).1), (hms d hd).2⟩)
    (fun _ hd => (mem_filter.mp hd).2)
    (fun d => weight 6 d / (d : ℝ))
    (fun d _ => div_nonneg (weight_nonneg (by norm_num) d) (by positivity))
  refine hmain.trans ?_
  calc
    _ ≤ 2 * (H : ℝ) * ∑ g ∈ Icc 1 (J^2),
        ((2 * Real.exp 12) / (J : ℝ))^2 * (weight 6 g ^ 2 / (g : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro g hg
      have hg' : 0 < g := (mem_Icc.mp hg).1
      have hgR : (0 : ℝ) < g := by exact_mod_cast hg'
      have hb := weighted_multiples_tail (s := mediumSet D J) (fun d hd => (hms d hd).1) hJ hg'
      have ha : 0 ≤ ∑ d ∈ (mediumSet D J).filter (fun d => g ∣ d),
          weight 6 d / (d : ℝ) / (d : ℝ) :=
        Finset.sum_nonneg fun d _ => div_nonneg
          (div_nonneg (weight_nonneg (by norm_num) d) (by positivity)) (by positivity)
      have hb' : (∑ d ∈ (mediumSet D J).filter (fun d => g ∣ d),
          weight 6 d / (d : ℝ) / (d : ℝ)) ≤
          (2 * Real.exp 12) * weight 6 g / ((g : ℝ) * (J : ℝ)) := by
        simpa only [div_div, ← pow_two] using hb
      calc
        _ ≤ (g : ℝ) * ((2 * Real.exp 12) * weight 6 g / ((g : ℝ) * (J : ℝ)))^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hb' 2) hgR.le
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ 2 * (H : ℝ) * (((2 * Real.exp 12) / (J : ℝ))^2 *
            (Real.exp 60 * (1 + Real.log ((J^2 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (weight_sq_harmonic (J^2)) (by positivity)) (by positivity)
        _ = _ := by ring

private lemma log_budget {Y n : ℕ} (hY : 2 ≤ Y) (hn : 0 < n) (hnY : n ≤ 2*Y) :
    0 ≤ Real.log (n : ℝ) ∧ 1 + Real.log (n : ℝ) ≤ 2 * Real.log (8*(Y : ℝ)) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hY' : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have h4 : Real.log 4 ≥ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2:ℝ)⁻¹ by positivity)
    rw [Real.log_inv] at h
    norm_num at h
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith
  have h8 : Real.log (8*(Y : ℝ)) ≥ 1 :=
    h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hle : (n : ℝ) ≤ 2*(Y : ℝ) := by exact_mod_cast hnY
  have h := Real.log_le_log (by linarith : (0 : ℝ) < n)
    (show (n : ℝ) ≤ 8*(Y : ℝ) by linarith)
  exact ⟨Real.log_nonneg hnR, by linarith⟩

private lemma scaled_small_moment {D J H M₀ : ℕ} {L : ℝ}
    (hJ₂ : J^2 ≤ H) (hJ₀ : 0 ≤ 1 + Real.log (J : ℝ))
    (hJL : 1 + Real.log (J : ℝ) ≤ L) :
    (∑ b ∈ Icc 1 H, (smallSum D J (M₀+b*D) / (J : ℝ)) ^ 2) ≤
      2 * (H : ℝ) * (Real.exp 12)^2 * Real.exp 60 * L^3 / (J : ℝ)^2 := by
  simp only [div_pow]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (small_moment (D := D) (M := M₀) hJ₂).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ₀ hJL 3) (by positivity))

private lemma scaled_medium_moment {D J H M₀ : ℕ} {L : ℝ}
    (hJ : 0 < J) (hJH : J^4 ≤ H)
    (hJ₂L : 1 + Real.log ((J^2 : ℕ) : ℝ) ≤ L) :
    (∑ b ∈ Icc 1 H, (Real.exp 12 * L * mediumSum D J (M₀+b*D))^2) ≤
      8 * (H : ℝ) * (Real.exp 12)^4 * Real.exp 60 * L^3 / (J : ℝ)^2 := by
  let A := Real.exp 12
  let B := Real.exp 60
  change (∑ b ∈ Icc 1 H, (A * L * mediumSum D J (M₀+b*D))^2) ≤
    8 * (H : ℝ) * A^4 * B * L^3 / (J : ℝ)^2
  simp only [mul_pow, ← Finset.mul_sum]
  calc
    _ ≤ (A^2 * L^2) * (8 * (H : ℝ) * A^2 * B *
        (1 + Real.log ((J^2 : ℕ) : ℝ)) / (J : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (medium_moment (D := D) (M := M₀) hJ hJH) (by positivity)
    _ ≤ (A^2 * L^2) * (8 * (H : ℝ) * A^2 * B * L / (J : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ₂L (by dsimp [A,B]; positivity)) (by positivity))
        (by positivity)
    _ = _ := by ring

private lemma progression_large_moment {D J H M₀ Y : ℕ} (hY : 2 ≤ Y) (hJ : 0 < J)
    (hn : ∀ b ∈ Icc 1 H, 0 < M₀+b*D)
    (hloc : ∀ b ∈ Icc 1 H, M₀+b*D ≤ 2*Y) :
    (∑ b ∈ Icc 1 H, (largeSum D J (M₀+b*D))^2) ≤
      8 * (H : ℝ) * (Real.exp 12)^2 * (2 * Real.log (8*(Y : ℝ)))^3 / (J : ℝ)^2 := by
  let A := Real.exp 12
  let L := 2 * Real.log (8*(Y : ℝ))
  let W (b : ℕ) := largeSum D J (M₀+b*D)
  change (∑ b ∈ Icc 1 H, W b ^ 2) ≤ 8 * (H : ℝ) * A^2 * L^3 / (J : ℝ)^2
  calc
    _ ≤ ∑ b ∈ Icc 1 H, 8 * A^2 * L^3 / (J : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hW₀,hW₁,hW₂⟩ := large_bounds (D := D) (hn b hb) hJ
      obtain ⟨hlog₀,hlog₁⟩ := log_budget hY (hn b hb) (hloc b hb)
      change 1 + Real.log ((M₀+b*D : ℕ) : ℝ) ≤ L at hlog₁
      have hL : 0 ≤ L := by linarith
      have h₁ : W b ≤ A * L :=
        hW₁.trans (mul_le_mul_of_nonneg_left hlog₁ (Real.exp_pos 12).le)
      have h₂ : W b ≤ (A * L) * (8 * L / (J : ℝ)^2) := by
        apply hW₂.trans
        exact mul_le_mul (mul_le_mul_of_nonneg_left hlog₁ (Real.exp_pos 12).le)
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
          (by dsimp [A]; positivity)
      rw [pow_two (W b)]
      exact (mul_le_mul h₁ h₂ hW₀ (by dsimp [A]; positivity)).trans_eq
        (show (A * L) * ((A * L) * (8 * L / (J : ℝ)^2)) =
          8 * A^2 * L^3 / (J : ℝ)^2 by ring)
    _ = _ := by simp [Nat.card_Icc]; ring

private lemma sum_three_squares {s : Finset ℕ} {f x z w : ℕ → ℝ} {E U V T : ℝ}
    (hf : ∀ b ∈ s, 0 ≤ f b ∧ f b ≤ E * (x b + z b + w b))
    (hx : ∑ b ∈ s, x b ^ 2 ≤ U) (hz : ∑ b ∈ s, z b ^ 2 ≤ V)
    (hw : ∑ b ∈ s, w b ^ 2 ≤ T) :
    (∑ b ∈ s, f b ^ 2) ≤ 3 * E^2 * (U + V + T) := by
  calc
    _ ≤ ∑ b ∈ s, 3 * E^2 * (x b ^ 2 + z b ^ 2 + w b ^ 2) := by
      apply Finset.sum_le_sum
      intro b hb
      calc
        _ ≤ (E * (x b + z b + w b))^2 := pow_le_pow_left₀ (hf b hb).1 (hf b hb).2 2
        _ ≤ _ := by
          rw [mul_pow]
          have hh : (x b + z b + w b)^2 ≤ 3 * (x b ^ 2 + z b ^ 2 + w b ^ 2) := by
            nlinarith [sq_nonneg (x b-z b), sq_nonneg (x b-w b), sq_nonneg (z b-w b)]
          exact (mul_le_mul_of_nonneg_left hh (sq_nonneg E)).trans_eq (by ring)
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hz) hw) (by positivity)

end

end FixedEvenProgressionTailProof

open FixedEvenProgressionTailProof in
theorem Conjectures.Goldbach.FixedEvenProgressionAbsoluteRamanujanTail : (by
  classical
  exact
    let c := fun (q n : ℕ) => ∑ d ∈ q.divisors.filter (fun d => d ∣ n),
      (d : ℝ) * (ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (D J n q : ℕ) => if J < q ∧ q.Coprime D ∧ Squarefree q then
      |c q n|/(q.totient : ℝ)^2 else 0
    ∃ C : ℝ, 0 < C ∧ ∀ Y D H M₀ J : ℕ,
      2 ≤ Y → 0 < D → 0 < J → J^4 ≤ H → D*H ≤ Y →
      (∀ b ∈ Finset.Icc 1 H, Y ≤ M₀+b*D ∧ M₀+b*D ≤ 2*Y) →
      (∀ b ∈ Finset.Icc 1 H, Summable (a D J (M₀+b*D))) ∧
      (∑ b ∈ Finset.Icc 1 H, (∑' q : ℕ, a D J (M₀+b*D) q)^2) ≤
        C * (H : ℝ) * (Real.log (8*(Y : ℝ)))^3/(J : ℝ)^2) := by
  classical
  dsimp only
  let A := Real.exp 12
  let B := Real.exp 60
  let E := 4 * A
  use 8 * (3 * E^2 * (2*A^2*B + 8*A^4*B + 8*A^2))
  constructor
  · dsimp [E, A, B]
    positivity
  intro Y D H M₀ J hY hD hJ hJH hDH hloc
  let L := 2 * Real.log (8*(Y : ℝ))
  have hJ₂ : J^2 ≤ H := by
    have h1 : 1 ≤ J^2 := Nat.one_le_pow _ _ hJ
    calc
      _ ≤ J^2 * J^2 := Nat.le_mul_of_pos_right _ h1
      _ = J^4 := by ring
      _ ≤ _ := hJH
  have hJ₁ : J ≤ J^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hJ
  have hHY : H ≤ Y := (by simpa using Nat.le_mul_of_pos_left H hD : H ≤ D*H).trans hDH
  have hJL : 1 + Real.log (J : ℝ) ≤ L :=
    (log_budget hY hJ ((hJ₁.trans (hJ₂.trans hHY)).trans (by omega))).2
  have hJ₂L : 1 + Real.log ((J^2 : ℕ) : ℝ) ≤ L :=
    (log_budget hY (by positivity : 0 < J^2) ((hJ₂.trans hHY).trans (by omega))).2
  have hJ₀ : 0 ≤ 1 + Real.log (J : ℝ) := by
    have h : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith [Real.log_nonneg h]
  let a (n q : ℕ) : ℝ := if J < q ∧ q.Coprime D ∧ Squarefree q then
    |∑ d ∈ q.divisors.filter (fun d => d ∣ n),
      (d : ℝ) * (ArithmeticFunction.moebius (q/d) : ℝ)|/(q.totient : ℝ)^2 else 0
  change (∀ b ∈ Icc 1 H, Summable (a (M₀+b*D))) ∧
    (∑ b ∈ Icc 1 H, (∑' q : ℕ, a (M₀+b*D) q)^2) ≤ _
  have ha (n q : ℕ) : 0 ≤ a n q := by
    unfold a
    split <;> positivity
  have hpartial (n : ℕ) (hn : 0 < n) (S : Finset ℕ) :
      (∑ q ∈ S, a n q) ≤ E *
        (∑ d ∈ divisorWeight D n, weight 6 d / (max d J : ℕ)) :=
    partial_tail hJ hn S
  have hn (b : ℕ) (hb : b ∈ Icc 1 H) : 0 < M₀+b*D := by
    have := (hloc b hb).1
    omega
  refine ⟨fun b hb => summable_of_sum_le (ha _) (hpartial _ (hn b hb)), ?_⟩
  let X (b : ℕ) := smallSum D J (M₀+b*D) / (J : ℝ)
  let Z (b : ℕ) := A * L * mediumSum D J (M₀+b*D)
  let W (b : ℕ) := largeSum D J (M₀+b*D)

  have hpoint (b : ℕ) (hb : b ∈ Icc 1 H) :
      0 ≤ (∑' q : ℕ, a (M₀+b*D) q) ∧
      (∑' q : ℕ, a (M₀+b*D) q) ≤ E * (X b + Z b + W b) := by
    have hval := Real.tsum_le_of_sum_le (ha _) (hpartial _ (hn b hb))
    have hnon : 0 ≤ ∑' q : ℕ, a (M₀+b*D) q := tsum_nonneg (ha _)
    have hmed : 0 ≤ mediumSum D J (M₀+b*D) :=
      Finset.sum_nonneg (fun d _ => div_nonneg (weight_nonneg (by norm_num) _) (by positivity))
    have hZ' : (Real.exp 12 * (1 + Real.log ((M₀+b*D : ℕ) : ℝ))) *
        mediumSum D J (M₀+b*D) ≤ Z b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_budget hY (hn b hb) (hloc b hb).2).2
          (Real.exp_pos 12).le) hmed
    have hbound : (∑' q : ℕ, a (M₀+b*D) q) ≤ E * (X b + Z b + W b) := by
      refine hval.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp [E,A]; positivity))
      exact (divisor_split (D := D) (J := J) (hn b hb)).trans
        (add_le_add_left (add_le_add_right hZ' _) _)
    exact ⟨hnon, hbound⟩
  have hX := scaled_small_moment (D := D) (M₀ := M₀) hJ₂ hJ₀ hJL
  have hZ := scaled_medium_moment (D := D) (M₀ := M₀) hJ hJH hJ₂L
  have hW := progression_large_moment hY hJ hn (fun b hb => (hloc b hb).2)
  refine (sum_three_squares (x := X) (z := Z) (w := W) hpoint hX hZ hW).trans_eq ?_
  dsimp [L]
  ring
