import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

theorem Conjectures.Goldbach.PortRestoreSmallPrimeChains : (by
  classical
  exact
    ∀ (N : ℕ), 0 < N → ∀ (S P : Finset ℕ) (term : ℕ → ℝ),
      (∀ n ∈ S, n < N) → (∀ p ∈ P, p.Prime) →
      (∀ n ∈ S,
        term n ≤ ArithmeticFunction.vonMangoldt n * ((n : ℝ) / N) *
          (1 - (n : ℝ) / N)) →
      (∑ n ∈ S, term n) ≤
        (∑ n ∈ S.filter (fun n => ∀ p ∈ P, ¬ p ∣ n), term n) +
          (P.card : ℝ) * (Real.log N / 4)) := by
  classical
  intro N hN S P term hS hP hterm
  let keep (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
  let removed := S.filter (fun n => ¬ keep n)
  let chain (p : ℕ) := (p ^ Nat.log p N).divisors
  let weight (n : ℕ) := ArithmeticFunction.vonMangoldt n / 4
  let charge (p n : ℕ) := if n ∈ chain p then weight n else 0
  have weight_nonneg (n : ℕ) : 0 ≤ weight n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
  have charge_nonneg (p n : ℕ) : 0 ≤ charge p n := by
    by_cases h : n ∈ chain p
    · simpa [charge, h] using weight_nonneg n
    · simp [charge, h]
  have term_le_weight (n : ℕ) (hn : n ∈ S) : term n ≤ weight n := by
    let x : ℝ := (n : ℝ) / N
    have hquarter : x * (1 - x) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (x - 1 / 2)]
    calc
      term n ≤ ArithmeticFunction.vonMangoldt n * x * (1 - x) := hterm n hn
      _ = ArithmeticFunction.vonMangoldt n * (x * (1 - x)) := mul_assoc ..
      _ ≤ ArithmeticFunction.vonMangoldt n * (1 / 4) :=
        mul_le_mul_of_nonneg_left hquarter ArithmeticFunction.vonMangoldt_nonneg
      _ = weight n := by simp [weight, div_eq_mul_inv]
  have weight_le_charges (n : ℕ) (hn : n ∈ removed) :
      weight n ≤ ∑ p ∈ P, charge p n := by
    have ⟨hnS, hnBad⟩ := Finset.mem_filter.mp hn
    by_cases hpow : IsPrimePow n
    · obtain ⟨q, k, hq, _, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
      change ¬ (∀ p ∈ P, ¬ p ∣ q ^ k) at hnBad
      simp only [not_forall, not_not] at hnBad
      obtain ⟨p, hpP, hpdvd⟩ := hnBad
      have hp := hP p hpP
      have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd)
      subst p
      have hklog : k ≤ Nat.log q N :=
        Nat.le_log_of_pow_le hq.one_lt (hS (q ^ k) hnS).le
      have hmem : q ^ k ∈ chain q :=
        Nat.mem_divisors.mpr ⟨pow_dvd_pow q hklog, pow_ne_zero _ hq.ne_zero⟩
      calc
        weight (q ^ k) = charge q (q ^ k) := by simp [charge, hmem]
        _ ≤ ∑ p ∈ P, charge p (q ^ k) :=
          Finset.single_le_sum (fun p _ => charge_nonneg p (q ^ k)) hpP
    · have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow
      simpa [weight, hz] using Finset.sum_nonneg (fun p (_ : p ∈ P) => charge_nonneg p n)
  have charge_sum (p : ℕ) (hpP : p ∈ P) :
      (∑ n ∈ removed, charge p n) ≤ Real.log N / 4 := by
    have hp := hP p hpP
    have hpos : 0 < ((p ^ Nat.log p N : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hp.pos (Nat.log p N)
    have hle : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ N := by
      exact_mod_cast Nat.pow_log_le_self p hN.ne'
    calc
      (∑ n ∈ removed, charge p n) = ∑ n ∈ removed.filter (fun n => n ∈ chain p), weight n := by
        rw [Finset.sum_filter (s := removed) (p := fun n => n ∈ chain p)]
      _ ≤ ∑ n ∈ chain p, weight n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => weight_nonneg n)
      _ = Real.log ((p ^ Nat.log p N : ℕ) : ℝ) / 4 := by
        simp only [weight, chain, div_eq_mul_inv, ← Finset.sum_mul,
          ArithmeticFunction.vonMangoldt_sum]
      _ ≤ Real.log N / 4 :=
        div_le_div_of_nonneg_right (Real.log_le_log hpos hle) (by norm_num)
  have removed_sum : (∑ n ∈ removed, term n) ≤ (P.card : ℝ) * (Real.log N / 4) := by
    calc
      (∑ n ∈ removed, term n) ≤ ∑ n ∈ removed, ∑ p ∈ P, charge p n :=
        Finset.sum_le_sum fun n hn =>
          (term_le_weight n (Finset.mem_filter.mp hn).1).trans (weight_le_charges n hn)
      _ = ∑ p ∈ P, ∑ n ∈ removed, charge p n := Finset.sum_comm
      _ ≤ ∑ _p ∈ P, Real.log N / 4 := Finset.sum_le_sum charge_sum
      _ = (P.card : ℝ) * (Real.log N / 4) := by simp
  change (∑ n ∈ S, term n) ≤ (∑ n ∈ S.filter keep, term n) + _
  rw [← Finset.sum_filter_add_sum_filter_not S keep term]
  exact add_le_add (le_refl _) removed_sum
