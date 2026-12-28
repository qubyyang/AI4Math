import Mathlib

theorem Conjectures.Goldbach.LiouvilleRed2MissedTargetCertificate : (∀ (X l u q d r n : ℕ) (t E : ℝ), 4 ≤ X → Even X → l ≤ u → u ≤ X → 0 < q → 0 < d → (q : ℝ) ≤ Real.log ((X : ℝ) + 2) → (d : ℝ) ≤ Real.log ((X : ℝ) + 2) → r < q → 0 ≤ t → t ≤ 1 → n ∈ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)) → |(∑ m ∈ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)), (ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2))| ≤ E → 4 ≤ X ∧ Even X ∧ X % 2 = 0 ∧ l ≤ u ∧ u ≤ X ∧ l < n ∧ n ≤ u ∧ n ≤ X ∧ Nat.Prime n ∧ 2 ≤ n ∧ n < X ∧ n % q = r ∧ r < q ∧ 0 < q ∧ 0 < d ∧ r ≤ n ∧ d ^ 2 ∣ X - n ∧ d ^ 2 * ((X - n) / d ^ 2) = X - n ∧ (X - n) / d ^ 2 ≤ X - n ∧ (X - n) / d ^ 2 < X ∧ n + (X - n) = X ∧ (q : ℝ) ≤ Real.log ((X : ℝ) + 2) ∧ (d : ℝ) ≤ Real.log ((X : ℝ) + 2) ∧ 0 ≤ Real.log ((X : ℝ) + 2) ∧ 0 ≤ t ∧ t ≤ 1 ∧ |(ArithmeticFunction.moebius ((X - n) / d ^ 2) : ℝ)| ≤ 1 ∧ |t ^ ArithmeticFunction.cardFactors ((X - n) / d ^ 2)| ≤ 1 ∧ |((ArithmeticFunction.moebius ((X - n) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - n) / d ^ 2))| ≤ 1 ∧ -1 ≤ ((ArithmeticFunction.moebius ((X - n) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - n) / d ^ 2)) ∧ ((ArithmeticFunction.moebius ((X - n) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - n) / d ^ 2)) ≤ 1 ∧ |(-t) ^ ArithmeticFunction.cardFactors ((X - n) / d ^ 2)| ≤ 1 ∧ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).Nonempty ∧ 1 ≤ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card ∧ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card ≤ u - l ∧ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card ≤ X ∧ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)) ⊆ Finset.Ioc l u ∧ |(∑ m ∈ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)), (ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2))| ≤ E ∧ -E ≤ (∑ m ∈ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)), (ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2)) ∧ (∑ m ∈ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)), (ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2)) ≤ E ∧ 0 ≤ E ∧ |(∑ m ∈ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)), (ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2))| ≤ (((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card : ℝ) ∧ (∑ m ∈ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)), |(ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2)|) ≤ (((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card : ℝ) ∧ (∃ s : ℕ, X - n = d ^ 2 * s)) := by
  intro X l u q d r n t E hX4 hXeven hlu huX hq hd hq_log hd_log hrq ht0 ht1 hn hE
  have hn' := Finset.mem_filter.mp hn
  have hn_mem := Finset.mem_Ioc.mp hn'.1
  have hln : l < n := hn_mem.1
  have hnu : n ≤ u := hn_mem.2
  have hn_prime : n.Prime := hn'.2.1
  have hn_lt : n < X := hn'.2.2.1
  have hn_mod : n % q = r := hn'.2.2.2.1
  have hn_dvd : d ^ 2 ∣ X - n := hn'.2.2.2.2
  have hμ : ∀ m : ℕ, |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := fun m => by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hpow : ∀ k : ℕ, |t ^ k| ≤ 1 := fun k => by
    rw [abs_of_nonneg (pow_nonneg ht0 k)]
    exact pow_le_one₀ ht0 ht1
  have hterm : ∀ m : ℕ, |(ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2)| ≤ 1 := fun m => by
    rw [abs_mul]
    exact le_trans (mul_le_mul (hμ _) (hpow _) (abs_nonneg _) zero_le_one) (by norm_num)
  have hfn := hterm n
  have hcard_ul : ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card ≤ u - l :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp [Nat.card_Ioc])
  have hsum_abs : (∑ m ∈ (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n), |(ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2)|) ≤ (((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card : ℝ) := by
    calc ∑ m ∈ (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n), |(ArithmeticFunction.moebius ((X - m) / d ^ 2) : ℝ) * t ^ ArithmeticFunction.cardFactors ((X - m) / d ^ 2)|
        ≤ ∑ _m ∈ (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n), (1 : ℝ) :=
          Finset.sum_le_sum (fun m _ => hterm m)
      _ = (((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d ^ 2 ∣ X - n)).card : ℝ) := by simp
  refine ⟨hX4, hXeven, Nat.even_iff.mp hXeven, hlu, huX, hln, hnu, le_trans hnu huX, hn_prime, hn_prime.two_le, hn_lt, hn_mod, hrq, hq, hd, hn_mod ▸ Nat.mod_le n q, hn_dvd, Nat.mul_div_cancel' hn_dvd, Nat.div_le_self _ _, lt_of_le_of_lt (Nat.div_le_self _ _) (by omega), by omega, hq_log, hd_log, Real.log_nonneg (by linarith), ht0, ht1, hμ _, hpow _, hfn, (abs_le.mp hfn).1, (abs_le.mp hfn).2, ?_, ⟨n, hn⟩, Finset.card_pos.mpr ⟨n, hn⟩, hcard_ul, by omega, Finset.filter_subset _ _, hE, (abs_le.mp hE).1, (abs_le.mp hE).2, le_trans (abs_nonneg _) hE, le_trans (Finset.abs_sum_le_sum_abs _ _) hsum_abs, hsum_abs, hn_dvd⟩
  rw [abs_pow, abs_neg, abs_of_nonneg ht0]
  exact pow_le_one₀ ht0 ht1
