import Mathlib

theorem Conjectures.Goldbach.JointshiftRoughFactorCount : (by
  classical
  exact ∀ n x : ℕ,
    x ∈ (Finset.Ico 2 n).filter (fun x =>
      (∀ p : ℕ, p ∈ x.primeFactors → (n : ℝ) ^ (50 / 309 : ℝ) ≤ (p : ℝ)) ∧
      ¬ x.Prime ∧ (n - x).Prime) →
    x.primeFactorsList.length ∈ Finset.Icc 2 6) := by
  classical
  intro n x hx
  rcases Finset.mem_filter.mp hx with ⟨hx, hrough, hcomposite, _⟩
  rcases Finset.mem_Ico.mp hx with ⟨hx2, hxn⟩
  have hx0 : x ≠ 0 := by omega
  have hprod : x.primeFactorsList.prod = x := by
    first | exact Nat.prod_primeFactorsList hx0 | exact?
  have hprime : ∀ p ∈ x.primeFactorsList, Nat.Prime p := by
    intro p hp
    first
    | exact Nat.prime_of_mem_primeFactorsList hp
    | exact (Nat.mem_primeFactorsList.mp hp).1
    | exact?
  have hdvd : ∀ p ∈ x.primeFactorsList, p ∣ x := by
    intro p hp
    first
    | exact Nat.dvd_of_mem_primeFactorsList hp
    | exact (Nat.mem_primeFactorsList.mp hp).2.1
    | exact (Nat.mem_primeFactorsList.mp hp).2
    | rw [← hprod]
      exact List.dvd_prod hp
    | exact?
  have hlen : 2 ≤ x.primeFactorsList.length := by
    cases he : x.primeFactorsList with
    | nil =>
      rw [he] at hprod
      simp at hprod
      omega
    | cons p l =>
      cases l with
      | nil =>
        have hp : p.Prime := hprime p (by simp [he])
        rw [he] at hprod
        simp at hprod
        exact False.elim (hcomposite (hprod ▸ hp))
      | cons q l => simp [he]
  have hn : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  let a : ℝ := (n : ℝ) ^ (50 / 309 : ℝ)
  have ha : 1 ≤ a := by
    apply Real.one_le_rpow hn
    norm_num
  have hb : ∀ p ∈ x.primeFactorsList, a ≤ (p : ℝ) := by
    intro p hp
    apply hrough
    apply Nat.mem_primeFactors.mpr
    exact ⟨hprime p hp, hdvd p hp, hx0⟩
  have hl : ∀ l : List ℕ, (∀ p ∈ l, a ≤ (p : ℝ)) →
      a ^ l.length ≤ (l.prod : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      have hp := h p (by simp)
      have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simpa only [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul] using
        (mul_le_mul hp ht (pow_nonneg (by linarith) _) (Nat.cast_nonneg p))
  have hbound : a ^ x.primeFactorsList.length ≤ (x : ℝ) := by
    simpa only [hprod] using hl x.primeFactorsList hb
  apply Finset.mem_Icc.mpr
  refine ⟨hlen, ?_⟩
  by_contra h
  have h7 : 7 ≤ x.primeFactorsList.length := by omega
  have hpow : a ^ 7 ≤ a ^ x.primeFactorsList.length := by
    exact pow_le_pow_right₀ ha h7
  have hlarge : (n : ℝ) ≤ a ^ 7 := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (n : ℝ) ^ ((50 / 309 : ℝ) * (7 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = a ^ 7 := by
        dsimp [a]
        rw [Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
        norm_num [Real.rpow_natCast]
  have hlt : (x : ℝ) < (n : ℝ) := by exact_mod_cast hxn
  exact (not_le_of_gt hlt) (hlarge.trans (hpow.trans hbound))
