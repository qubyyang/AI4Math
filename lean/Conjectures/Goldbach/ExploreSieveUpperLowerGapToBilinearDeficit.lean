import Mathlib

private lemma pow_length_le_prod {z : ℝ} (hz : 0 ≤ z) :
    ∀ l : List ℕ, (∀ r ∈ l, z ≤ (r : ℝ)) → z ^ l.length ≤ (l.prod : ℝ)
  | [], _ => by simp
  | a :: t, h => by
    have ha : z ≤ (a : ℝ) := h a (by simp)
    have ht : z ^ t.length ≤ (t.prod : ℝ) :=
      pow_length_le_prod hz t (fun r hr => h r (by simp [hr]))
    have hpow : 0 ≤ z ^ t.length := pow_nonneg hz _
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    exact mul_le_mul ha ht hpow (hz.trans ha)

theorem Conjectures.Goldbach.ExploreSieveUpperLowerGapToBilinearDeficit : (letI := Classical.propDecidable;
∀ (N : ℕ) (z L U U₂ : ℝ),
  16 ≤ N → 2 ∣ N → 2 ≤ z → (N : ℝ) < z ^ 3 →
  let A_rough : Finset ℕ := (Finset.Ico 2 N).filter (fun p : ℕ =>
    Nat.Prime p ∧ 2 ≤ N - p ∧
    ∀ r : ℕ, Nat.Prime r → r ∣ (N - p) → z ≤ (r : ℝ));
  L ≤ (A_rough.card : ℝ) → (A_rough.card : ℝ) ≤ U →
  ((A_rough.filter (fun p : ℕ => (N - p).primeFactorsList.length = 2)).card : ℝ) ≤ U₂ →
  let r2 : ℝ := (((Finset.Ico 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ);
  let pi_z : ℝ := (((Finset.Icc 2 (Nat.floor z)).filter Nat.Prime).card : ℝ);
  L - U₂ ≤ r2 ∧ r2 ≤ U + pi_z) := by
  intro N z L U U₂ hN _heven hz hNz A_rough hL hU hU₂ r2 pi_z
  let R2 : Finset ℕ := @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))
    (fun _ => Classical.propDecidable _) (Finset.Ico 2 N)
  let A2 : Finset ℕ := @Finset.filter ℕ (fun p : ℕ => (N - p).primeFactorsList.length = 2)
    (fun _ => Classical.propDecidable _) A_rough
  let P_small : Finset ℕ := @Finset.filter ℕ Nat.Prime
    (fun _ => Classical.propDecidable _) (Finset.Icc 2 (Nat.floor z))
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hz1 : (1 : ℝ) ≤ z := by linarith
  constructor
  · have hsub : A_rough ⊆ R2 ∪ A2 := by
      intro p hp
      have hp' := hp
      simp only [A_rough, Finset.mem_filter] at hp'
      rcases hp' with ⟨hpIco, hpPrime, h2, hrough⟩
      set m := N - p with hm_def
      have hm0 : m ≠ 0 := by omega
      have hm1 : m ≠ 1 := by omega
      have hlen_pos : 1 ≤ m.primeFactorsList.length := by
        cases hlist : m.primeFactorsList with
        | nil =>
          have hprod := Nat.prod_primeFactorsList hm0
          rw [hlist, List.prod_nil] at hprod
          exact absurd hprod.symm hm1
        | cons _ _ => simp
      have hlen_le : m.primeFactorsList.length ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ m.primeFactorsList.length := by omega
        have hpow_le : z ^ m.primeFactorsList.length ≤ (m.primeFactorsList.prod : ℝ) :=
          pow_length_le_prod hz0 m.primeFactorsList fun r hr =>
            hrough r (Nat.prime_of_mem_primeFactorsList hr) (Nat.dvd_of_mem_primeFactorsList hr)
        rw [Nat.prod_primeFactorsList hm0] at hpow_le
        have hmN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N p
        have hz3 : z ^ 3 ≤ z ^ m.primeFactorsList.length := pow_le_pow_right₀ hz1 h3
        linarith
      have hcases : m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2 := by omega
      rcases hcases with h1 | h2len
      · apply Finset.mem_union_left
        simp only [R2, Finset.mem_filter]
        refine ⟨hpIco, hpPrime, ?_⟩
        cases hlist : m.primeFactorsList with
        | nil => simp [hlist] at h1
        | cons q t =>
          cases t with
          | nil =>
            have hprod := Nat.prod_primeFactorsList hm0
            rw [hlist, List.prod_singleton] at hprod
            have hq : Nat.Prime q :=
              Nat.prime_of_mem_primeFactorsList (n := m) (by rw [hlist]; simp)
            rwa [← hm_def, ← hprod]
          | cons _ _ => simp [hlist] at h1
      · apply Finset.mem_union_right
        simp only [A2, Finset.mem_filter]
        exact ⟨hp, h2len⟩
    have hcard : A_rough.card ≤ R2.card + A2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le R2 A2)
    have hcardR : (A_rough.card : ℝ) ≤ (R2.card : ℝ) + (A2.card : ℝ) := by exact_mod_cast hcard
    change L - U₂ ≤ (R2.card : ℝ)
    linarith
  · have hdiff : (R2 \ A_rough).card ≤ P_small.card := by
      refine Finset.card_le_card_of_injOn (fun p => N - p) ?_ ?_
      · intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpR2, hpNotA⟩
        simp only [R2, Finset.mem_filter] at hpR2
        rcases hpR2 with ⟨hpIco, hpPrime, hmPrime⟩
        have hltz : ((N - p : ℕ) : ℝ) < z := by
          by_contra hge
          have hge' : z ≤ ((N - p : ℕ) : ℝ) := not_lt.mp hge
          apply hpNotA
          simp only [A_rough, Finset.mem_filter]
          refine ⟨hpIco, hpPrime, hmPrime.two_le, ?_⟩
          intro r hr hdvd
          have hreq : r = N - p := (hmPrime.eq_one_or_self_of_dvd r hdvd).resolve_left hr.ne_one
          rwa [hreq]
        simp only [P_small, Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_Icc.mpr ⟨hmPrime.two_le, Nat.le_floor hltz.le⟩, hmPrime⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hp₁R2 := (Finset.mem_sdiff.mp hp₁).1
        have hp₂R2 := (Finset.mem_sdiff.mp hp₂).1
        simp only [R2, Finset.mem_filter] at hp₁R2 hp₂R2
        have hp₁Ico := hp₁R2.1
        have hp₂Ico := hp₂R2.1
        rw [Finset.mem_Ico] at hp₁Ico hp₂Ico
        omega
    have hsub : R2 ⊆ (R2 \ A_rough) ∪ A_rough := by
      intro p hp
      by_cases hA : p ∈ A_rough
      · exact Finset.mem_union_right _ hA
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hA⟩)
    have hcard : R2.card ≤ A_rough.card + P_small.card := by
      have h1 : R2.card ≤ (R2 \ A_rough).card + A_rough.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hcardR : (R2.card : ℝ) ≤ (A_rough.card : ℝ) + (P_small.card : ℝ) := by exact_mod_cast hcard
    change (R2.card : ℝ) ≤ U + (P_small.card : ℝ)
    linarith
