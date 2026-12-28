import Mathlib

theorem Conjectures.Goldbach.BlueHeckeFiberLongCertificate : (∀ (C : ℝ) (N0 n q h k : ℕ), 0 < C → 4 ≤ N0 → N0 ≤ n → Even n → q ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)) → h ∈ Finset.Ioc ((Nat.log 2 n) ^ 5) (n / q) → k ∈ ((Finset.range (n + 1)).filter (fun k => k + h * q ≤ n)) → |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Ioc ((Nat.log 2 n) ^ 5) (n / q1), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 4 → 0 < C ∧ 4 ≤ N0 ∧ N0 ≤ n ∧ 4 ≤ n ∧ Even n ∧ n % 2 = 0 ∧ 2 ≤ Nat.log 2 n ∧ 2 ^ (Nat.log 2 n) ≤ n ∧ n < 2 ^ ((Nat.log 2 n) + 1) ∧ 32 ≤ (Nat.log 2 n) ^ 5 ∧ 256 ≤ (Nat.log 2 n) ^ 8 ∧ (Nat.log 2 n) ^ 8 ≤ n ∧ 256 ≤ n ∧ 1 ≤ (n / (Nat.log 2 n) ^ 8) ∧ (n / (Nat.log 2 n) ^ 8) ≤ n ∧ (n / (Nat.log 2 n) ^ 8) < q ∧ q ≤ 2 * (n / (Nat.log 2 n) ^ 8) ∧ 0 < q ∧ (Nat.log 2 n) ^ 5 < h ∧ 32 < h ∧ h ≤ n / q ∧ 0 < h ∧ h * q ≤ n ∧ h ≤ n ∧ 0 < h * q ∧ k + h * q ≤ n ∧ k ≤ n ∧ k < n ∧ k < k + h * q ∧ (k + h * q) % q = k % q ∧ k ∈ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)) ∧ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).Nonempty ∧ 1 ≤ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card ∧ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card ≤ n + 1 ∧ (1 : ℝ) ≤ (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ) ∧ (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ) ≤ (n : ℝ) + 1 ∧ (∀ j ∈ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)), j ≤ n ∧ j % q = k % q) ∧ (∀ p : ℕ, Nat.Prime p → |(if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p then Real.log ((p : ℕ) : ℝ) else -Real.log ((p : ℕ) : ℝ)) else 0)| = Real.log (p : ℝ)) ∧ (∀ p : ℕ, ¬ Nat.Prime p → (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p then Real.log ((p : ℕ) : ℝ) else -Real.log ((p : ℕ) : ℝ)) else 0) = 0) ∧ |(if Nat.Prime k then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k then Real.log ((k : ℕ) : ℝ) else -Real.log ((k : ℕ) : ℝ)) else 0)| ≤ Real.log (n : ℝ) ∧ |(if Nat.Prime (k + h * q) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k + h * q), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k + h * q) then Real.log (((k + h * q) : ℕ) : ℝ) else -Real.log (((k + h * q) : ℕ) : ℝ)) else 0)| ≤ Real.log (n : ℝ) ∧ |(if Nat.Prime k then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k then Real.log ((k : ℕ) : ℝ) else -Real.log ((k : ℕ) : ℝ)) else 0) * (if Nat.Prime (k + h * q) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k + h * q), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k + h * q) then Real.log (((k + h * q) : ℕ) : ℝ) else -Real.log (((k + h * q) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ)| ≤ (Real.log (n : ℝ)) ^ 2 ∧ 5 < Real.log (n : ℝ) ∧ 1 < Real.log (n : ℝ) ∧ 1 < (Real.log (n : ℝ)) ^ 4 ∧ 0 < (Real.log (n : ℝ)) ^ 4 ∧ |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Ioc ((Nat.log 2 n) ^ 5) (n / q1), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 4 ∧ 0 < C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 4 ∧ |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Ioc ((Nat.log 2 n) ^ 5) (n / q1), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| * (Real.log (n : ℝ)) ^ 4 ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) ∧ |(∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Ioc ((Nat.log 2 n) ^ 5) (n / q1), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))| ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) ∧ -(C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) / (Real.log (n : ℝ)) ^ 4) ≤ (∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Ioc ((Nat.log 2 n) ^ 5) (n / q1), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ)) ∧ (∃ d : ℕ, k + h * q + d = n ∧ k + d ≤ n)) := by
  intro C N0 n q h k hC hN0 hn heven hq hh hk hbound
  have h4n : 4 ≤ n := le_trans hN0 hn
  have hlog2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2pow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt_2pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h32_L5 : 32 ≤ (Nat.log 2 n) ^ 5 := by
    have : 2 ^ 5 ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog2 5
    omega
  have h256_L8 : 256 ≤ (Nat.log 2 n) ^ 8 := by
    have : 2 ^ 8 ≤ (Nat.log 2 n) ^ 8 := Nat.pow_le_pow_left hlog2 8
    omega
  obtain ⟨hQ_lt_q, hq_le_2Q⟩ := Finset.mem_Ioc.mp hq
  have h1_Q : 1 ≤ n / (Nat.log 2 n) ^ 8 := by omega
  have hL8_le_n : (Nat.log 2 n) ^ 8 ≤ n := by
    by_contra hlt
    push_neg at hlt
    have := Nat.div_eq_of_lt hlt
    omega
  have h256_n : 256 ≤ n := le_trans h256_L8 hL8_le_n
  have hQ_le_n : n / (Nat.log 2 n) ^ 8 ≤ n := Nat.div_le_self n _
  obtain ⟨hL5_lt_h, hh_le_nq⟩ := Finset.mem_Ioc.mp hh
  have hq_pos : 0 < q := by omega
  have hh_pos : 0 < h := by omega
  have hhq_le_n : h * q ≤ n :=
    calc h * q ≤ (n / q) * q := Nat.mul_le_mul_right q hh_le_nq
      _ ≤ n := Nat.div_mul_le_self n q
  have hh_le_n : h ≤ n := le_trans (Nat.le_mul_of_pos_right h hq_pos) hhq_le_n
  have hhq_pos : 0 < h * q := Nat.mul_pos hh_pos hq_pos
  have hk_add_le : k + h * q ≤ n := (Finset.mem_filter.mp hk).2
  have hmod : (k + h * q) % q = k % q := Nat.add_mul_mod_self_right k h q
  have hk_mem : k ∈ (Finset.range (n + 1)).filter (fun j => j % q = k % q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩
  have hne : ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).Nonempty := ⟨k, hk_mem⟩
  have hcard_ge : 1 ≤ ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card :=
    Finset.one_le_card.mpr hne
  have hcard_le : ((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card ≤ n + 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hcard_ge_R : (1 : ℝ) ≤ (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ) := by
    exact_mod_cast hcard_ge
  have hcard_le_R : (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast hcard_le
  have hw_prime : ∀ p : ℕ, Nat.Prime p →
      |(if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p then Real.log ((p : ℕ) : ℝ) else -Real.log ((p : ℕ) : ℝ)) else 0)| = Real.log (p : ℝ) := by
    intro p hp
    rw [if_pos hp]
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    split_ifs <;> simp [abs_of_nonneg hlog_nn]
  have hw_not_prime : ∀ p : ℕ, ¬ Nat.Prime p →
      (if Nat.Prime p then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff p then Real.log ((p : ℕ) : ℝ) else -Real.log ((p : ℕ) : ℝ)) else 0) = 0 := by
    intro p hp
    rw [if_neg hp]
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hwk_le : |(if Nat.Prime k then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k then Real.log ((k : ℕ) : ℝ) else -Real.log ((k : ℕ) : ℝ)) else 0)| ≤ Real.log (n : ℝ) := by
    by_cases hp : Nat.Prime k
    · rw [hw_prime k hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega : k ≤ n))
    · rw [hw_not_prime k hp, abs_zero]
      exact hlog_n_nn
  have hwkhq_le : |(if Nat.Prime (k + h * q) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k + h * q), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k + h * q) then Real.log (((k + h * q) : ℕ) : ℝ) else -Real.log (((k + h * q) : ℕ) : ℝ)) else 0)| ≤ Real.log (n : ℝ) := by
    by_cases hp : Nat.Prime (k + h * q)
    · rw [hw_prime (k + h * q) hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk_add_le)
    · rw [hw_not_prime (k + h * q) hp, abs_zero]
      exact hlog_n_nn
  have hsingle : |(if Nat.Prime k then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k then Real.log ((k : ℕ) : ℝ) else -Real.log ((k : ℕ) : ℝ)) else 0) * (if Nat.Prime (k + h * q) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k + h * q), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k + h * q) then Real.log (((k + h * q) : ℕ) : ℝ) else -Real.log (((k + h * q) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ)| ≤ (Real.log (n : ℝ)) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (((Finset.range (n + 1)).filter (fun j => j % q = k % q)).card : ℝ))]
    calc _ ≤ _ / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hcard_ge_R
      _ = _ := div_one _
      _ ≤ Real.log (n : ℝ) * Real.log (n : ℝ) := mul_le_mul hwk_le hwkhq_le (abs_nonneg _) hlog_n_nn
      _ = (Real.log (n : ℝ)) ^ 2 := by ring
  have h5_log : 5 < Real.log (n : ℝ) := by
    have hexp : Real.exp 5 < (n : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h5_lt : Real.exp 5 < 243 := by
        rw [h5]
        calc (Real.exp 1) ^ 5 < 3 ^ 5 := by gcongr
          _ = 243 := by norm_num
      have hn_ge : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h256_n
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 5) hexp
    rwa [Real.log_exp] at hlog
  have h1_log : 1 < Real.log (n : ℝ) := by linarith
  have h1_log4 : 1 < (Real.log (n : ℝ)) ^ 4 := one_lt_pow₀ h1_log (by norm_num)
  have hlog4_pos : 0 < (Real.log (n : ℝ)) ^ 4 := by linarith
  have hcleared : _ ≤ C * (n : ℝ) * (((n / (Nat.log 2 n) ^ 8) : ℕ) : ℝ) :=
    (le_div_iff₀ hlog4_pos).mp hbound
  refine ⟨hC, hN0, hn, h4n, heven, Nat.even_iff.mp heven, hlog2, h2pow_le, hlt_2pow,
    h32_L5, h256_L8, hL8_le_n, h256_n, h1_Q, hQ_le_n, hQ_lt_q, hq_le_2Q, hq_pos,
    hL5_lt_h, by omega, hh_le_nq, hh_pos, hhq_le_n, hh_le_n, hhq_pos,
    hk_add_le, by omega, by omega, by omega, hmod, hk_mem, hne, hcard_ge, hcard_le,
    hcard_ge_R, hcard_le_R, ?_, hw_prime, hw_not_prime, hwk_le, hwkhq_le, hsingle,
    h5_log, h1_log, h1_log4, hlog4_pos, hbound, ?_, hcleared, ?_, (abs_le.mp hbound).1,
    ⟨n - (k + h * q), by omega, by omega⟩⟩
  · intro j hj
    obtain ⟨hj_r, hj_m⟩ := Finset.mem_filter.mp hj
    exact ⟨by have := Finset.mem_range.mp hj_r; omega, hj_m⟩
  · positivity
  · nlinarith [abs_nonneg (∑ q1 ∈ Finset.Ioc (n / (Nat.log 2 n) ^ 8) (2 * (n / (Nat.log 2 n) ^ 8)), ∑ h1 ∈ Finset.Ioc ((Nat.log 2 n) ^ 5) (n / q1), ∑ k1 ∈ (Finset.range (n + 1)).filter (fun k => k + h1 * q1 ≤ n), (if Nat.Prime k1 then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 k1, (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff k1 then Real.log ((k1 : ℕ) : ℝ) else -Real.log ((k1 : ℕ) : ℝ)) else 0) * (if Nat.Prime (k1 + h1 * q1) then (if 0 ≤ ((Polynomial.X : Polynomial ℤ) * (∏ j ∈ Finset.Icc 1 (k1 + h1 * q1), (1 - (Polynomial.X : Polynomial ℤ) ^ j) ^ 24)).coeff (k1 + h1 * q1) then Real.log (((k1 + h1 * q1) : ℕ) : ℝ) else -Real.log (((k1 + h1 * q1) : ℕ) : ℝ)) else 0) / (((Finset.range (n + 1)).filter (fun j => j % q1 = k1 % q1)).card : ℝ))]
