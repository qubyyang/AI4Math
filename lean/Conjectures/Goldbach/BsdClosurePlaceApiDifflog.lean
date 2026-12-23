import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

section DifflogHelpers

open Conjectures.Bsd.SeedPlace NumberField Real Ideal
open scoped Pointwise

private lemma cp_norm_rat_diff (p : Nat.Primes) (q : ℚ) :
    ‖(q : Cp p)‖ = ‖(q : Padic p.val)‖ := by
  rw [← map_ratCast (algebraMap (Padic p.val) (Cp p)) q]
  exact PadicComplex.norm_extends' p.val (q : Padic p.val)

private lemma cp_norm_int_diff (p : Nat.Primes) (z : ℤ) :
    ‖(z : Cp p)‖ = ‖(z : Padic p.val)‖ := by
  rw [← Rat.cast_intCast z, cp_norm_rat_diff, Rat.cast_intCast]

private lemma cp_norm_nat_diff (p : Nat.Primes) (n : ℕ) :
    ‖(n : Cp p)‖ = ‖(n : Padic p.val)‖ := by
  rw [← Rat.cast_natCast n, cp_norm_rat_diff, Rat.cast_natCast]

private lemma neg_log_cp_norm_nat (p : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    -Real.log ‖(n : Cp p)‖ = (multiplicity p.val n : ℝ) * Real.log p.val := by
  rw [cp_norm_nat_diff]
  have hne : (n : Padic p.val) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast n,
    Real.log_zpow]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]

private lemma neg_log_cp_norm_int (p : Nat.Primes) {z : ℤ} (hz : z ≠ 0) :
    -Real.log ‖(z : Cp p)‖ = (multiplicity p.val z.natAbs : ℝ) * Real.log p.val := by
  have hnorm : ‖(z : Cp p)‖ = ‖(z.natAbs : Cp p)‖ := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  rw [hnorm]
  exact neg_log_cp_norm_nat p (Int.natAbs_ne_zero.mpr hz)

private lemma log_nat_eq_sum_multiplicity {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (multiplicity p n : ℝ) * Real.log p := by
  have hfact : n.factorization.prod (fun p k => p ^ k) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (multiplicity p n) := by
    conv_lhs => rw [← hfact]
    rw [Finsupp.prod_of_support_subset _ (by rw [Nat.support_factorization]) _ (by simp)]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
  rw [hprod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)

private lemma differentIdeal_gal_invariant {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (σ : Gal(K/ℚ)) :
    σ • differentIdeal ℤ (𝓞 K) = differentIdeal ℤ (𝓞 K) := by
  have hle : ∀ τ : Gal(K/ℚ), differentIdeal ℤ (𝓞 K) ≤ τ • differentIdeal ℤ (𝓞 K) := by
    intro τ
    have hD_ne : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
    have hτD_ne : τ • differentIdeal ℤ (𝓞 K) ≠ ⊥ := by
      intro h
      apply hD_ne
      have := congrArg (fun I => τ⁻¹ • I) h
      simpa using this
    rw [differentialIdeal_le_iff (A := ℤ) (K := ℚ) (B := 𝓞 K) (L := K) hτD_ne]
    rintro _ ⟨x, hx, rfl⟩
    have hinv_eq : τ⁻¹ x ∈ ((differentIdeal ℤ (𝓞 K))⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [FractionalIdeal.mem_inv_iff (by simpa using hD_ne)]
      intro y hy
      rw [FractionalIdeal.mem_coeIdeal] at hy
      obtain ⟨yo, hyo, rfl⟩ := hy
      have hτy : τ (algebraMap (𝓞 K) K yo) ∈ ((τ • differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        rw [FractionalIdeal.mem_coeIdeal]
        refine ⟨τ • yo, Ideal.smul_mem_pointwise_smul_iff.mpr hyo, rfl⟩
      have hmul : x * τ (algebraMap (𝓞 K) K yo) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
        (FractionalIdeal.mem_inv_iff (by simpa using hτD_ne)).mp hx _ hτy
      rw [FractionalIdeal.mem_one_iff] at hmul ⊢
      obtain ⟨b, hb⟩ := hmul
      refine ⟨τ⁻¹ • b, ?_⟩
      have h1 : (τ⁻¹ : Gal(K/ℚ)) (algebraMap (𝓞 K) K b) =
          (τ⁻¹ : Gal(K/ℚ)) (x * (τ : Gal(K/ℚ)) (algebraMap (𝓞 K) K yo)) :=
        congrArg (fun z => (τ⁻¹ : Gal(K/ℚ)) z) hb
      have hinv_τ : (τ⁻¹ : Gal(K/ℚ)) ((τ : Gal(K/ℚ)) (algebraMap (𝓞 K) K yo)) =
          algebraMap (𝓞 K) K yo := by
        change (τ⁻¹ * τ) (algebraMap (𝓞 K) K yo) = _
        simp
      rw [map_mul, hinv_τ] at h1
      exact h1
    have htr : Algebra.trace ℚ K (τ⁻¹ x) = Algebra.trace ℚ K x :=
      Algebra.trace_eq_of_algEquiv τ⁻¹ x
    have hself := (differentialIdeal_le_iff (A := ℤ) (K := ℚ) (B := 𝓞 K) (L := K) hD_ne).mp
      le_rfl
    have hmem : Algebra.trace ℚ K (τ⁻¹ x) ∈ (1 : Submodule ℤ ℚ) :=
      hself ⟨τ⁻¹ x, hinv_eq, rfl⟩
    rwa [htr] at hmem
  apply le_antisymm
  · intro z hz
    have hz' : σ⁻¹ • z ∈ differentIdeal ℤ (𝓞 K) := Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp hz
    have h1 : σ⁻¹ • z ∈ σ⁻¹ • differentIdeal ℤ (𝓞 K) := hle σ⁻¹ hz'
    exact Ideal.smul_mem_pointwise_smul_iff.mp h1
  · exact hle σ

private lemma multiplicity_discr_le {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) :
    multiplicity p.val (discr K).natAbs ≤
      Module.finrank ℚ K * (1 + multiplicity p.val (Module.finrank ℚ K)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  set n := Module.finrank ℚ K
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set v := multiplicity p.val n
  set pI : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have hpI_prime : pI.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast p.property.ne_zero)).mpr
    (Int.prime_iff_natAbs_prime.mpr p.property)
  have : pI.IsPrime := hpI_prime
  have hpI_ne_bot : pI ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast p.property.ne_zero
  set D : Ideal (𝓞 K) := differentIdeal ℤ (𝓞 K)
  have hD_ne_bot : D ≠ ⊥ := differentIdeal_ne_bot
  set I : Ideal (𝓞 K) := (Ideal.map (algebraMap ℤ (𝓞 K)) pI) ^ (1 + v)
  have hmap_ne_bot : Ideal.map (algebraMap ℤ (𝓞 K)) pI ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hpI_ne_bot
  have hI_ne_bot : I ≠ ⊥ := pow_ne_zero _ hmap_ne_bot
  have hnot_le : ¬ (D ≤ I) := by
    intro hle
    have htr_le := (differentialIdeal_le_iff (A := ℤ) (K := ℚ) (B := 𝓞 K) (L := K) hI_ne_bot).mp hle
    set x : K := ((p.val : K) ^ (1 + v))⁻¹
    have hx_mem : x ∈ (I⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [FractionalIdeal.mem_inv_iff (by simpa using hI_ne_bot)]
      intro y hy
      have hI_eq : I = Ideal.span {((p.val : 𝓞 K) ^ (1 + v))} := by
        simp [I, pI, Ideal.map_span, Ideal.span_singleton_pow]
      rw [FractionalIdeal.mem_coeIdeal] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      rw [hI_eq, Ideal.mem_span_singleton] at hb
      obtain ⟨c, rfl⟩ := hb
      rw [FractionalIdeal.mem_one_iff]
      refine ⟨c, ?_⟩
      have hp_ne : ((p.val : K) ^ (1 + v)) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
      simp only [x, map_mul, map_pow, map_natCast]
      field_simp [hp_ne]
    have htr_mem : Algebra.trace ℚ K x ∈ (1 : Submodule ℤ ℚ) := htr_le ⟨x, hx_mem, rfl⟩
    have htr_val : Algebra.trace ℚ K x = (n : ℚ) / (p.val : ℚ) ^ (1 + v) := by
      have hx_eq : x = algebraMap ℚ K (((p.val : ℚ) ^ (1 + v))⁻¹) := by simp [x]
      rw [hx_eq, Algebra.trace_algebraMap, nsmul_eq_mul, div_eq_mul_inv]
    rw [htr_val] at htr_mem
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ℚ) = (n : ℚ) / (p.val : ℚ) ^ (1 + v) := by
      simpa [Submodule.mem_one] using htr_mem
    have hp_ne_q : (p.val : ℚ) ^ (1 + v) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
    have hmul_q : (n : ℚ) = (z : ℚ) * (p.val : ℚ) ^ (1 + v) := by
      rw [hz, div_mul_cancel₀ _ hp_ne_q]
    have hmul_z : (n : ℤ) = z * (p.val : ℤ) ^ (1 + v) := by exact_mod_cast hmul_q
    have hdvd_z : (p.val : ℤ) ^ (1 + v) ∣ (n : ℤ) := ⟨z, by rw [hmul_z, mul_comm]⟩
    have hdvd : p.val ^ (1 + v) ∣ n := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_z)
    have hle_v : 1 + v ≤ v := (multiplicity_dvd_iff_le hn_ne).mp hdvd
    omega
  have hprimes_ne : (Ideal.primesOver pI (𝓞 K)).Nonempty := by
    have h := IsDedekindDomain.primesOver_ncard_ne_zero pI (𝓞 K)
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.ncard_empty] at h
    exact h rfl
  obtain ⟨P, hP_mem⟩ := hprimes_ne
  haveI : P.IsPrime := hP_mem.1
  haveI : P.LiesOver pI := hP_mem.2
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hpI_ne_bot hP_mem
  set e := Ideal.ramificationIdx P ℤ
  set f := Ideal.inertiaDeg P ℤ
  set d := multiplicity P D
  have hmult_eq : ∀ Q ∈ Ideal.primesOver pI (𝓞 K), multiplicity Q D = d := by
    intro Q hQ
    haveI : Q.IsPrime := hQ.1
    haveI : Q.LiesOver pI := hQ.2
    obtain ⟨σ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup pI P Q Gal(K/ℚ)
    have hinv := differentIdeal_gal_invariant σ
    have hpow_dvd_iff : ∀ k : ℕ, (σ • P) ^ k ∣ D ↔ P ^ k ∣ D := by
      intro k
      constructor
      · intro ⟨R, hR⟩
        refine ⟨σ⁻¹ • R, ?_⟩
        have h1 := congrArg (fun J => σ⁻¹ • J) hR
        have hinv' : σ⁻¹ • D = D := differentIdeal_gal_invariant σ⁻¹
        simpa [hinv', smul_mul_smul_comm] using h1
      · intro ⟨R, hR⟩
        refine ⟨σ • R, ?_⟩
        have h1 := congrArg (fun J => σ • J) hR
        rw [hinv] at h1
        simpa [smul_mul_smul_comm] using h1
    have hPp : Prime P := Ideal.prime_of_isPrime hP_ne_bot hP_mem.1
    have hQp : Prime (σ • P) :=
      Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver hpI_ne_bot hQ) hQ.1
    have hfinP : FiniteMultiplicity P D :=
      FiniteMultiplicity.of_prime_left hPp hD_ne_bot
    have hfinQ : FiniteMultiplicity (σ • P) D :=
      FiniteMultiplicity.of_prime_left hQp hD_ne_bot
    apply le_antisymm
    · exact hfinP.pow_dvd_iff_le_multiplicity.mp
        ((hpow_dvd_iff _).mp (pow_multiplicity_dvd (σ • P) D))
    · exact hfinQ.pow_dvd_iff_le_multiplicity.mp
        ((hpow_dvd_iff _).mpr (pow_multiplicity_dvd P D))
  have hd_le : d ≤ e * (1 + v) := by
    by_contra hgt
    push Not at hgt
    apply hnot_le
    rw [← Ideal.dvd_iff_le]
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI_ne_bot hD_ne_bot]
    rw [Multiset.le_iff_count]
    intro Q
    by_cases hQ_mem : Q ∈ UniqueFactorizationMonoid.normalizedFactors I
    · have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ_mem
      have hQ_irr : Irreducible Q := hQp.irreducible
      have hQ_prime : Q.IsPrime := Ideal.isPrime_of_prime hQp
      have hQ_dvd_I : Q ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ_mem
      have hQ_ne_bot : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ_mem
      have hQ_dvd_p : Q ∣ Ideal.map (algebraMap ℤ (𝓞 K)) pI :=
        hQp.dvd_of_dvd_pow hQ_dvd_I
      have hQ_over : Q.LiesOver pI := by
        constructor
        have hcomap_prime : (Q.comap (algebraMap ℤ (𝓞 K))).IsPrime := hQ_prime.comap _
        have hpI_le : pI ≤ Q.comap (algebraMap ℤ (𝓞 K)) := by
          rw [← Ideal.map_le_iff_le_comap]
          exact Ideal.dvd_iff_le.mp hQ_dvd_p
        exact (hpI_prime.isMaximal hpI_ne_bot).eq_of_le hcomap_prime.ne_top hpI_le
      have hQ_in : Q ∈ Ideal.primesOver pI (𝓞 K) := ⟨hQ_prime, hQ_over⟩
      haveI : Q.IsPrime := hQ_prime
      haveI : Q.LiesOver pI := hQ_over
      have heQ : Ideal.ramificationIdx Q ℤ = e := by
        rw [← ramificationIdxIn_eq_ramificationIdx pI Q Gal(K/ℚ),
          ramificationIdxIn_eq_ramificationIdx pI P Gal(K/ℚ)]
      have hcount_I : (UniqueFactorizationMonoid.normalizedFactors I).count Q = e * (1 + v) := by
        have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors (b := I) hQ_irr
        rw [normalize_eq] at h1
        rw [← h1, multiplicity_pow hQp]
        have := IsDedekindDomain.ramificationIdx_eq_multiplicity pI Q hmap_ne_bot
        rw [← this, heQ, mul_comm]
      have hcount_D : (UniqueFactorizationMonoid.normalizedFactors D).count Q = d := by
        have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors (b := D) hQ_irr
        rw [normalize_eq] at h1
        rw [← h1, hmult_eq Q hQ_in]
      rw [hcount_I, hcount_D]
      exact hgt.le
    · rw [Multiset.count_eq_zero.mpr hQ_mem]
      exact Nat.zero_le _
  have hnorm_eq : (discr K).natAbs = D.absNorm := (NumberField.absNorm_differentIdeal K (𝓞 K)).symm
  rw [hnorm_eq]
  have hprod : D = (UniqueFactorizationMonoid.normalizedFactors D).prod :=
    (Ideal.prod_normalizedFactors_eq_self hD_ne_bot).symm
  have hnorm_prod : D.absNorm =
      ((UniqueFactorizationMonoid.normalizedFactors D).map Ideal.absNorm).prod := by
    conv_lhs => rw [hprod]
    exact map_multiset_prod Ideal.absNorm _
  rw [hnorm_prod]
  have hmult_prod : ∀ s : Multiset (Ideal (𝓞 K)),
      (∀ Q ∈ s, Q ≠ ⊥ ∧ Prime Q) →
      multiplicity p.val (s.map Ideal.absNorm).prod =
        (s.map fun Q => multiplicity p.val Q.absNorm).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp [multiplicity_one_right]
    | cons Q s ih =>
      intro hs
      have ⟨hQ0, _⟩ := hs Q (Multiset.mem_cons_self Q s)
      have hQnorm_ne : Q.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hQ0
      have hsnorm_ne : (s.map Ideal.absNorm).prod ≠ 0 := by
        intro h0
        have hmem0 : (0 : ℕ) ∈ s.map Ideal.absNorm := by
          exact Multiset.prod_eq_zero_iff.mp h0
        obtain ⟨R, hR, hR0⟩ := Multiset.mem_map.mp hmem0
        exact Ideal.absNorm_eq_zero_iff.not.mpr (hs R (Multiset.mem_cons_of_mem hR)).1 hR0
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [Nat.multiplicity_mul hQnorm_ne hsnorm_ne, ih (fun R hR => hs R (Multiset.mem_cons_of_mem hR))]
  rw [hmult_prod _ (fun Q hQ =>
    ⟨UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ,
      UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ⟩)]
  have hsum_le : ((UniqueFactorizationMonoid.normalizedFactors D).map
      fun Q => multiplicity p.val Q.absNorm).sum =
      ∑ Q ∈ (Ideal.primesOver pI (𝓞 K)).toFinset, Ideal.inertiaDeg Q ℤ * d := by
    rw [show ((UniqueFactorizationMonoid.normalizedFactors D).map
          fun Q => multiplicity p.val Q.absNorm).sum =
        ∑ Q ∈ (UniqueFactorizationMonoid.normalizedFactors D).toFinset,
          (UniqueFactorizationMonoid.normalizedFactors D).count Q * multiplicity p.val Q.absNorm by
      have h := Finset.sum_multiset_map_count
        (UniqueFactorizationMonoid.normalizedFactors D)
        (fun Q => multiplicity p.val Q.absNorm)
      simpa [smul_eq_mul] using h]
    have hterm : ∀ Q : Ideal (𝓞 K), Q ∈ (UniqueFactorizationMonoid.normalizedFactors D).toFinset →
        (UniqueFactorizationMonoid.normalizedFactors D).count Q * multiplicity p.val Q.absNorm =
        if Q ∈ (Ideal.primesOver pI (𝓞 K)).toFinset then Ideal.inertiaDeg Q ℤ * d else 0 := by
      intro Q hQ
      have hQmem := Multiset.mem_toFinset.mp hQ
      have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQmem
      have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQp
      have hQne : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQmem
      by_cases hQover : Q ∈ Ideal.primesOver pI (𝓞 K)
      · rw [ite_eq_left (Set.mem_toFinset.mpr hQover)]
        haveI : Q.IsPrime := hQover.1
        haveI : Q.LiesOver pI := hQover.2
        have hQabs : Q.absNorm = p.val ^ Ideal.inertiaDeg Q ℤ := by
          simpa [pI] using (Ideal.natAbs_pow_inertiaDeg (p := (p.val : ℤ)) Q).symm
        have hcount_D : (UniqueFactorizationMonoid.normalizedFactors D).count Q = d := by
          have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors (b := D) hQp.irreducible
          rw [normalize_eq] at h1
          rw [← h1, hmult_eq Q hQover]
        rw [hQabs, multiplicity_pow_self p.property.ne_zero p.property.prime.not_isUnit,
          hcount_D, mul_comm]
      · rw [ite_eq_right (by simpa using hQover)]
        haveI : Q.IsMaximal := hQprime.isMaximal hQne
        obtain ⟨q, m, _, hq_mem, hq_prime, hQabs⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
        have hne_pq : q ≠ p.val := by
          intro heq
          apply hQover
          refine ⟨hQprime, ⟨?_⟩⟩
          have hpI_le : pI ≤ Q.comap (algebraMap ℤ (𝓞 K)) := by
            rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← heq]
            simpa using hq_mem
          exact (hpI_prime.isMaximal hpI_ne_bot).eq_of_le (hQprime.comap _).ne_top hpI_le
        rw [hQabs, multiplicity_eq_zero_of_not_dvd]
        · simp
        · intro hdvd
          have := p.property.dvd_of_dvd_pow hdvd
          exact hne_pq ((Nat.prime_dvd_prime_iff_eq p.property hq_prime).mp this).symm
    have hsub_sum : ∑ Q ∈ (UniqueFactorizationMonoid.normalizedFactors D).toFinset,
        (UniqueFactorizationMonoid.normalizedFactors D).count Q * multiplicity p.val Q.absNorm =
        ∑ Q ∈ (Ideal.primesOver pI (𝓞 K)).toFinset, Ideal.inertiaDeg Q ℤ * d := by
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      apply Finset.sum_subset (fun Q hQ => (Finset.mem_filter.mp hQ).2)
      intro Q hQ hnot
      have hQmem : Q ∈ Ideal.primesOver pI (𝓞 K) := Set.mem_toFinset.mp hQ
      have hnot_fac : Q ∉ UniqueFactorizationMonoid.normalizedFactors D := by
        intro hfac
        exact hnot (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hfac, hQ⟩)
      have hQp : Prime Q := Ideal.prime_of_isPrime (Ideal.ne_bot_of_mem_primesOver hpI_ne_bot hQmem) hQmem.1
      have hd0 : d = 0 := by
        have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors (b := D) hQp.irreducible
        rw [normalize_eq] at h1
        rw [← hmult_eq Q hQmem, h1, Multiset.count_eq_zero.mpr hnot_fac]
      simp [hd0]
    exact hsub_sum
  rw [hsum_le]
  have hcard_eq : (Ideal.primesOver pI (𝓞 K)).toFinset.card = (Ideal.primesOver pI (𝓞 K)).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hsum_const : ∑ Q ∈ (Ideal.primesOver pI (𝓞 K)).toFinset, Ideal.inertiaDeg Q ℤ * d =
      (Ideal.primesOver pI (𝓞 K)).ncard * f * d := by
    have hfeq : ∀ Q ∈ (Ideal.primesOver pI (𝓞 K)).toFinset, Ideal.inertiaDeg Q ℤ = f := by
      intro Q hQ
      have hQmem := Set.mem_toFinset.mp hQ
      have : Q.IsPrime := hQmem.1
      have : Q.LiesOver pI := hQmem.2
      rw [← inertiaDegIn_eq_inertiaDeg pI Q Gal(K/ℚ),
        inertiaDegIn_eq_inertiaDeg pI P Gal(K/ℚ)]
    rw [Finset.sum_congr rfl (fun Q hQ => by rw [hfeq Q hQ]), Finset.sum_const, smul_eq_mul,
      hcard_eq, mul_assoc]
  rw [hsum_const]
  have hgal_eq : (Ideal.primesOver pI (𝓞 K)).ncard * e * f = n := by
    have h_main := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pI (𝓞 K) Gal(K/ℚ)
    rw [ramificationIdxIn_eq_ramificationIdx pI P Gal(K/ℚ),
      inertiaDegIn_eq_inertiaDeg pI P Gal(K/ℚ),
      IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K] at h_main
    rw [mul_assoc]
    exact h_main
  calc (Ideal.primesOver pI (𝓞 K)).ncard * f * d
      ≤ (Ideal.primesOver pI (𝓞 K)).ncard * f * (e * (1 + v)) := Nat.mul_le_mul_left _ hd_le
    _ = ((Ideal.primesOver pI (𝓞 K)).ncard * e * f) * (1 + v) := by ring
    _ = n * (1 + v) := by rw [hgal_eq]

private lemma diffLog_le_bound (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) :
    diffLog K p ≤ Real.log p.val - Real.log ‖(Module.finrank ℚ K : Cp p)‖ := by
  set n := Module.finrank ℚ K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hdisc_ne : discr K ≠ 0 := NumberField.discr_ne_zero K
  have hp_pos : (0 : ℝ) ≤ Real.log p.val :=
    Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  rw [diffLog, neg_log_cp_norm_int p hdisc_ne,
    sub_eq_add_neg, neg_log_cp_norm_nat p Module.finrank_pos.ne']
  have hpadic : (multiplicity p.val (discr K).natAbs : ℝ) ≤
      (n : ℝ) * (1 + (multiplicity p.val n : ℝ)) := by
    exact_mod_cast multiplicity_discr_le (K := K) p
  rw [div_le_iff₀ hn_pos]
  calc (multiplicity p.val (discr K).natAbs : ℝ) * Real.log p.val
      ≤ ((n : ℝ) * (1 + (multiplicity p.val n : ℝ))) * Real.log p.val :=
        mul_le_mul_of_nonneg_right hpadic hp_pos
    _ = (Real.log p.val + (multiplicity p.val n : ℝ) * Real.log p.val) * (n : ℝ) := by ring

end DifflogHelpers

theorem Conjectures.Goldbach.BsdClosurePlaceApiDifflog : (by classical exact (∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes), Conjectures.Bsd.SeedPlace.diffLog K p ≤ Real.log p.val - Real.log ‖(Module.finrank ℚ K : Conjectures.Bsd.SeedPlace.Cp p)‖) ∧ (∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (s : Finset Nat.Primes), (∀ p, p ∉ s → Conjectures.Bsd.SeedPlace.Unram K p) → Conjectures.Bsd.SeedPlace.rdLog K ≤ Real.log (Module.finrank ℚ K) + ∑ p ∈ s, Real.log p.val)) := by
  classical
  refine ⟨fun K _ _ _ p => diffLog_le_bound K p, ?_⟩
  intro K _ _ _ s hs
  set n := Module.finrank ℚ K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hdisc_ne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hnat_ne : (NumberField.discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdisc_ne
  have hdiscr_log : Real.log |(NumberField.discr K : ℝ)| =
      ∑ p ∈ (NumberField.discr K).natAbs.primeFactors,
        (multiplicity p (NumberField.discr K).natAbs : ℝ) * Real.log p := by
    have habs : |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact log_nat_eq_sum_multiplicity hnat_ne
  have h1 : Conjectures.Bsd.SeedPlace.rdLog K ≤ ∑ p ∈ s, Conjectures.Bsd.SeedPlace.diffLog K p := by
    rw [Conjectures.Bsd.SeedPlace.rdLog, hdiscr_log, Finset.sum_div]
    have hsub : ∑ p ∈ (NumberField.discr K).natAbs.primeFactors,
        (multiplicity p (NumberField.discr K).natAbs : ℝ) * Real.log p / n ≤
        ∑ p ∈ s, (multiplicity p.val (NumberField.discr K).natAbs : ℝ) * Real.log p.val / n := by
      have hsum_img : ∑ p ∈ s, (multiplicity p.val (NumberField.discr K).natAbs : ℝ) * Real.log p.val / n =
          ∑ q ∈ s.image (fun p : Nat.Primes => p.val),
            (multiplicity q (NumberField.discr K).natAbs : ℝ) * Real.log q / n := by
        symm
        exact Finset.sum_image (fun a _ b _ h => Subtype.ext h)
      rw [hsum_img]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq_dvd : q ∣ (NumberField.discr K).natAbs := Nat.dvd_of_mem_primeFactors hq
        refine Finset.mem_image.mpr ⟨⟨q, hq_prime⟩, ?_, rfl⟩
        by_contra hnot
        exact hs ⟨q, hq_prime⟩ hnot (Int.natCast_dvd.mpr hq_dvd)
      · intro q hq _
        obtain ⟨pr, _, rfl⟩ := Finset.mem_image.mp hq
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast pr.property.one_lt.le))) hn_pos.le
    refine le_trans hsub (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro p _
    rw [Conjectures.Bsd.SeedPlace.diffLog, neg_log_cp_norm_int p hdisc_ne]
  have h2 : ∑ p ∈ s, Conjectures.Bsd.SeedPlace.diffLog K p ≤
      (∑ p ∈ s, (multiplicity p.val n : ℝ) * Real.log p.val) + ∑ p ∈ s, Real.log p.val := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have hb := diffLog_le_bound K p
    rw [sub_eq_add_neg, neg_log_cp_norm_nat p Module.finrank_pos.ne'] at hb
    linarith
  have h3 : ∑ p ∈ s, (multiplicity p.val n : ℝ) * Real.log p.val ≤ Real.log (n : ℝ) := by
    rw [log_nat_eq_sum_multiplicity Module.finrank_pos.ne']
    have hsum_img : ∑ p ∈ s, (multiplicity p.val n : ℝ) * Real.log p.val =
        ∑ q ∈ s.image (fun p : Nat.Primes => p.val), (multiplicity q n : ℝ) * Real.log q := by
      symm
      exact Finset.sum_image (fun a _ b _ h => Subtype.ext h)
    rw [hsum_img]
    have hsub_sum : ∑ q ∈ (s.image (fun p : Nat.Primes => p.val)) ∩ n.primeFactors,
        (multiplicity q n : ℝ) * Real.log q =
        ∑ q ∈ s.image (fun p : Nat.Primes => p.val), (multiplicity q n : ℝ) * Real.log q := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro q hq hnot
      have hndvd : ¬ q ∣ n := by
        intro hdvd
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
        exact hnot (Finset.mem_inter.mpr ⟨hq,
          Nat.mem_primeFactors.mpr ⟨p.property, hdvd, Module.finrank_pos.ne'⟩⟩)
      rw [multiplicity_eq_zero_of_not_dvd hndvd]
      simp
    rw [← hsub_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro q hq _
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le))
  linarith
