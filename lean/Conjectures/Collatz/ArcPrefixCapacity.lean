import Mathlib

theorem Conjectures.Collatz.ArcPrefixCapacity : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (s n H : ℕ) (x a : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ → ℝ),
      (∀ i < s, seg n (x i) (a i) ∧ x i n < 2 * 3 ^ n) →
      Set.InjOn (fun i => x i n) (Set.Iio s) →
      (∀ i < s, ∀ j < n, a i j ≤ H ∧
        (∀ t ∈ Finset.Icc 1 H, 0 ≤ w i j t) ∧
        (∑ t ∈ Finset.Icc 1 H, w i j t) ≤ 1) →
      (∀ i < s, ∀ l < s, ∀ j < n, (∀ r < j, a i r = a l r) →
        ∀ t ∈ Finset.Icc 1 H, w i j t = w l j t) →
      (∑ i ∈ Finset.range s, ∏ j ∈ Finset.range n, w i j (a i j)) ≤ 1)) := by
  classical
  dsimp only
  intro s n H x a w hseg hend hweights hbranch
  have hodd (i : ℕ) (hi : i < s) (k : ℕ) (hk : k ≤ n) :
      (x i k : ℤ) = 2 * ((x i k / 2 : ℕ) : ℤ) + 1 := by
    have ho := (hseg i hi).1.1 k hk
    have he : x i k = 2 * (x i k / 2) + 1 := by omega
    exact_mod_cast he
  have hstep (i : ℕ) (hi : i < s) (k : ℕ) (hk : k < n) :
      (2 : ℤ) ^ a i k * (x i (k + 1) : ℤ) = 3 * (x i k : ℤ) + 1 := by
    exact_mod_cast ((hseg i hi).1.2 k hk).2
  have hcop : IsCoprime (3 : ℤ) 2 := by
    refine ⟨1, -1, ?_⟩
    norm_num
  have hwordUnique (i l : ℕ) (hi : i < s) (hl : l < s)
      (hword : ∀ k < n, a i k = a l k) : i = l := by
    let d (k : ℕ) : ℤ := ((x i k / 2 : ℕ) : ℤ) - ((x l k / 2 : ℕ) : ℤ)
    have hdstep (k : ℕ) (hk : k < n) :
        (2 : ℤ) ^ a i k * d (k + 1) = 3 * d k := by
      have hL := hstep l hl k hk
      rw [← hword k hk] at hL
      have he :
          (2 : ℤ) ^ a i k * ((x i (k + 1) : ℤ) - (x l (k + 1) : ℤ)) =
            3 * ((x i k : ℤ) - (x l k : ℤ)) := by
        rw [mul_sub, hstep i hi k hk, hL]
        ring
      rw [hodd i hi (k + 1) (by omega), hodd l hl (k + 1) (by omega),
        hodd i hi k (by omega), hodd l hl k (by omega)] at he
      dsimp only [d]
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination he
    have hdiv (k : ℕ) (hk : k ≤ n) : (3 : ℤ) ^ k ∣ d k := by
      induction k with
      | zero => simp
      | succ k ih =>
          obtain ⟨q, hq⟩ := ih (by omega)
          have hc : IsCoprime ((3 : ℤ) ^ (k + 1)) ((2 : ℤ) ^ a i k) := hcop.pow
          apply hc.dvd_of_dvd_mul_left
          refine ⟨q, ?_⟩
          rw [hdstep k (by omega), hq, pow_succ]
          ring
    have hi' : x i n / 2 < 3 ^ n := by
      have hb := (hseg i hi).2
      omega
    have hl' : x l n / 2 < 3 ^ n := by
      have hb := (hseg l hl).2
      omega
    have habs : |d n| < (3 : ℤ) ^ n := by
      simpa only [d, Nat.cast_pow, Nat.cast_ofNat] using
        (Int.abs_sub_lt_of_lt_lt hl' hi')
    have hz := Int.eq_zero_of_abs_lt_dvd (hdiv n le_rfl) habs
    dsimp only [d] at hz
    apply hend (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hl)
    change x i n = x l n
    have hI := hodd i hi n le_rfl
    have hL := hodd l hl n le_rfl
    omega
  have hexp (i : ℕ) (hi : i < s) (j : ℕ) (hj : j < n) :
      a i j ∈ Finset.Icc 1 H := by
    have hp := ((hseg i hi).1.2 j hj).1
    exact Finset.mem_Icc.mpr ⟨by omega, (hweights i hi j hj).1⟩
  let mass (j i : ℕ) : ℝ := ∏ k ∈ Finset.Ico j n, w i k (a i k)
  have hmass (d : ℕ) : ∀ (j : ℕ), j + d = n → ∀ (S : Finset ℕ),
      (∀ i ∈ S, i < s) →
      (∀ i ∈ S, ∀ l ∈ S, ∀ r < j, a i r = a l r) →
      (∑ i ∈ S, mass j i) ≤ 1 := by
    induction d with
    | zero =>
        intro j hj S hS hprefix
        have hjn : j = n := by omega
        have hc : S.card ≤ 1 := Finset.card_le_one_iff.mpr (by
          intro i l hi hl
          exact hwordUnique i l (hS i hi) (hS l hl) (by simpa [hjn] using hprefix i hi l hl))
        have hc' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hc
        simpa only [hjn, mass, Finset.Ico_self, Finset.prod_empty, Finset.sum_const,
          nsmul_eq_mul, mul_one] using hc'
    | succ d ih =>
        intro j hj S hS hprefix
        have hjn : j < n := by omega
        rcases S.eq_empty_or_nonempty with hS0 | ⟨p, hp⟩
        · simp [hS0]
        · let fiber (t : ℕ) := S.filter (fun i => a i j = t)
          have hf (t i : ℕ) (hi : i ∈ fiber t) : i ∈ S ∧ a i j = t :=
            Finset.mem_filter.mp hi
          have hmaps : ∀ i ∈ S, a i j ∈ Finset.Icc 1 H :=
            fun i hi => hexp i (hS i hi) j hjn
          calc
            (∑ i ∈ S, mass j i) =
                ∑ t ∈ Finset.Icc 1 H, ∑ i ∈ fiber t, mass j i :=
              (Finset.sum_fiberwise_of_maps_to hmaps (mass j)).symm
            _ ≤ ∑ t ∈ Finset.Icc 1 H, w p j t := by
              apply Finset.sum_le_sum
              intro t ht
              have hchild : (∑ i ∈ fiber t, mass (j + 1) i) ≤ 1 := by
                refine ih (j + 1) (by omega) (fiber t) (fun i hi => hS i (hf t i hi).1) ?_
                intro i hi l hl r hr
                by_cases hrj : r < j
                · exact hprefix i (hf t i hi).1 l (hf t l hl).1 r hrj
                · have hre : r = j := by omega
                  subst r
                  exact (hf t i hi).2.trans (hf t l hl).2.symm
              calc
                (∑ i ∈ fiber t, mass j i) =
                    w p j t * ∑ i ∈ fiber t, mass (j + 1) i := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hiS := (hf t i hi).1
                  have hsplit : mass j i = w i j (a i j) * mass (j + 1) i :=
                    Finset.prod_eq_prod_Ico_succ_bot hjn (fun k => w i k (a i k))
                  rw [hsplit, (hf t i hi).2, hbranch i (hS i hiS) p (hS p hp)
                    j hjn (hprefix i hiS p hp) t ht]
                _ ≤ w p j t * 1 :=
                  mul_le_mul_of_nonneg_left hchild ((hweights p (hS p hp) j hjn).2.1 t ht)
                _ = w p j t := mul_one _
            _ ≤ 1 := (hweights p (hS p hp) j hjn).2.2
  simpa only [mass, Nat.Ico_zero_eq_range] using
    (hmass n 0 (Nat.zero_add n) (Finset.range s)
      (fun _ hi => Finset.mem_range.mp hi) (fun _ _ _ _ r hr => by omega))
