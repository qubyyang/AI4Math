import Mathlib

theorem Conjectures.Goldbach.ExploreType2SemiprimeStripUpperToGoldbachLower : (letI := Classical.propDecidable;
∀ (N : ℕ) (z c₁ c₂ M : ℝ),
  16 ≤ N → 2 ∣ N → 2 ≤ z → (N : ℝ) < z ^ 3 →
  0 ≤ c₂ → c₂ < c₁ → 0 < M →
  let A_rough : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧
    ∀ r : ℕ, Nat.Prime r → r ∣ (N - p) → z ≤ (r : ℝ));
  c₁ * M ≤ (A_rough.card : ℝ) →
  ((A_rough.filter (fun p : ℕ => (N - p).primeFactorsList.length = 2)).card : ℝ) ≤ c₂ * M →
  (c₁ - c₂) * M ≤
    (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ)) := by
  intro N z c₁ c₂ M _ _ hz hNz3 _ _ _ A_rough hlow hsemi
  let R₂ : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))
      (fun _ => Classical.propDecidable _) (Finset.Ico 2 N)
  let A_semi : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => (N - p).primeFactorsList.length = 2)
      (fun _ => Classical.propDecidable _) A_rough
  have hprod_ge : ∀ (l : List ℕ), (∀ r ∈ l, z ≤ (r : ℝ)) → z ^ l.length ≤ (l.prod : ℝ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hall
      simp only [List.length_cons, List.prod_cons, pow_succ', Nat.cast_mul]
      have ha : z ≤ (a : ℝ) := hall a (List.mem_cons_self ..)
      have htl : z ^ tl.length ≤ (tl.prod : ℝ) := ih fun r hr => hall r (List.mem_cons_of_mem a hr)
      have hz0 : 0 ≤ z := by linarith
      exact mul_le_mul ha htl (pow_nonneg hz0 _) (hz0.trans ha)
  have hsub : A_rough ⊆ R₂ ∪ A_semi := by
    intro p hp
    have hp' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hp
    obtain ⟨hpIco, hpPrime, hNp2, hrough⟩ := hp'
    let m : ℕ := N - p
    have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_two) hNp2)
    have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
    have hpow : z ^ m.primeFactorsList.length ≤ (m : ℝ) := by
      have h1 := hprod_ge m.primeFactorsList fun r hr =>
        hrough r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)
      rwa [hprod] at h1
    have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N p
    have hlt3 : m.primeFactorsList.length < 3 := by
      by_contra hge
      have hge3 : 3 ≤ m.primeFactorsList.length := Nat.le_of_not_lt hge
      have hmono : z ^ 3 ≤ z ^ m.primeFactorsList.length :=
        pow_le_pow_right₀ (by linarith) hge3
      linarith
    have hpos : 0 < m.primeFactorsList.length := by
      by_contra h0
      have hlen0 : m.primeFactorsList.length = 0 := Nat.eq_zero_of_not_pos h0
      have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hlen0
      rw [hnil, List.prod_nil] at hprod
      have : 2 ≤ 1 := hprod ▸ hNp2
      exact Nat.not_succ_le_self 1 this
    rw [Finset.mem_union]
    by_cases hlen2 : m.primeFactorsList.length = 2
    · exact Or.inr ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hp, hlen2⟩)
    · left
      have hlen1 : m.primeFactorsList.length = 1 := by
        cases h : m.primeFactorsList.length with
        | zero => exact (Nat.ne_of_gt hpos h).elim
        | succ k =>
          cases k with
          | zero => rfl
          | succ k' =>
            cases k' with
            | zero => exact (hlen2 h).elim
            | succ k'' =>
              rw [h] at hlt3
              exact (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'')))) hlt3).elim
      obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hlen1
      have hmq : q = m := by simpa [hq] using hprod
      have hqmem : q ∈ m.primeFactorsList := by rw [hq]; exact List.mem_singleton_self q
      have hmPrime : Nat.Prime m := hmq ▸ Nat.prime_of_mem_primeFactorsList hqmem
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hpIco, hpPrime, hmPrime⟩
  have hcard_nat : A_rough.card ≤ R₂.card + A_semi.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le R₂ A_semi)
  have hcard : (A_rough.card : ℝ) ≤ (R₂.card : ℝ) + (A_semi.card : ℝ) := by
    exact_mod_cast hcard_nat
  change (c₁ - c₂) * M ≤ (R₂.card : ℝ)
  have hsemi' : (A_semi.card : ℝ) ≤ c₂ * M := hsemi
  linarith
