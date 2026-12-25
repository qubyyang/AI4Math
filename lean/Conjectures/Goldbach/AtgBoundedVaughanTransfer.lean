import Conjectures.Goldbach.ExploreVaughanIdentityExactFiniteDecomposition

theorem Conjectures.Goldbach.AtgBoundedVaughanTransfer : (by
  classical
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
    (ArithmeticFunction.moebius d : ℝ) * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let pp (n : ℕ) := ∑ x ∈ (R n).filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  exact ∀ n : ℕ, 40003 ≤ n → ∀ w : ℕ → ℝ, (∀ x ∈ R n, |w x| ≤ 1) → |(∑ x ∈ R n, w x * (v n x + ∑ e ∈ x.divisors.filter (cut n < ·), a n (x/e) * ArithmeticFunction.vonMangoldt e)) - ∑ x ∈ P n, w x * l x| ≤ pp n) := by
  classical
  intro W R P l cut v a pp n hn w hw
  have hsplit (m : ℕ) (f : ℕ → ℝ) :
      (∑ d ∈ m.divisors.filter (· ≤ cut n), f d) +
        (∑ d ∈ m.divisors.filter (cut n < ·), f d) = ∑ d ∈ m.divisors, f d := by
    simpa only [not_le] using
      Finset.sum_filter_add_sum_filter_not m.divisors (· ≤ cut n) f
  have hlog (m : ℕ) :
      l m - (∑ e ∈ m.divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e) =
        ∑ e ∈ m.divisors.filter (cut n < ·), ArithmeticFunction.vonMangoldt e := by
    have h := hsplit m ArithmeticFunction.vonMangoldt
    rw [ArithmeticFunction.vonMangoldt_sum] at h
    unfold l
    rw [← h, add_sub_cancel_left]
  have hmu (m : ℕ) :
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        if m = 1 then 1 else 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    split <;> simp
  have hpoint (x : ℕ) (hx : x ∈ R n) :
      v n x + (∑ e ∈ x.divisors.filter (cut n < ·),
        a n (x/e) * ArithmeticFunction.vonMangoldt e) = ArithmeticFunction.vonMangoldt x := by
    have hnx : n < 3 * x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1
    have hx4 : 4 ≤ x := by omega
    have hx0 : x ≠ 0 := by omega
    have hcut : cut n < x :=
      lt_of_le_of_lt (Nat.sqrt_le_self (Nat.sqrt n)) (Nat.sqrt_lt.mpr (by nlinarith))
    have hswap : v n x = ∑ e ∈ x.divisors.filter (cut n < ·),
        (∑ d ∈ (x/e).divisors.filter (· ≤ cut n), (ArithmeticFunction.moebius d : ℝ)) *
          ArithmeticFunction.vonMangoldt e := by
      simp only [v, hlog, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_comm' (t' := x.divisors.filter (cut n < ·))
        (s' := fun e => (x/e).divisors.filter (· ≤ cut n)) ?_
      intro d e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hd := VaughanAux.dvd_pair x d e hx0
      have he := VaughanAux.dvd_pair x e d hx0
      rw [mul_comm e d] at he
      constructor
      · rintro ⟨⟨hdx, hdle⟩, hex, helt⟩
        obtain ⟨h₁, h₂⟩ := he.mpr (hd.mp ⟨hdx, hex⟩)
        exact ⟨⟨h₂, hdle⟩, h₁, helt⟩
      · rintro ⟨⟨hdx, hdle⟩, hex, helt⟩
        obtain ⟨h₁, h₂⟩ := hd.mpr (he.mp ⟨hex, hdx⟩)
        exact ⟨⟨h₁, hdle⟩, h₂, helt⟩
    rw [hswap, ← Finset.sum_add_distrib]
    simp only [a, ← add_mul, hsplit, hmu]
    rw [Finset.sum_eq_single_of_mem x
      (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hx0⟩, hcut⟩)]
    · simp [Nat.div_self (Nat.pos_of_ne_zero hx0)]
    · intro e he hne
      have hdiv : x / e ≠ 1 := by
        intro h
        have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)
        rw [h, mul_one] at hm
        exact hne hm
      simp [hdiv]
  have hprime : (∑ x ∈ (R n).filter Nat.Prime, w x * ArithmeticFunction.vonMangoldt x) =
      ∑ x ∈ P n, w x * l x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr (s₁ := R n) (s₂ := R n) rfl
    (fun x hx => congrArg (w x * ·) (hpoint x hx)),
    ← Finset.sum_filter_add_sum_filter_not (R n) Nat.Prime
      (fun x => w x * ArithmeticFunction.vonMangoldt x), hprime, add_sub_cancel_left]
  unfold pp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (hw x (Finset.mem_filter.mp hx).1)
