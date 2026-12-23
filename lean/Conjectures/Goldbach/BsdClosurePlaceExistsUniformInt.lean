import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

section Helpers

open NumberField IsDedekindDomain
open Conjectures.Bsd.SeedPlace

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

private lemma cp_norm_natCast_eq (n : ℕ) : ‖(n : Cp p)‖ = ‖(n : ℚ_[p.val])‖ := by
  have : (n : Cp p) = algebraMap ℚ_[p.val] (Cp p) (n : ℚ_[p.val]) := by simp
  rw [this, norm_algebraMap']

private lemma cp_norm_intCast_le_one (z : ℤ) : ‖(z : Cp p)‖ ≤ 1 := by
  have : (z : Cp p) = algebraMap ℚ_[p.val] (Cp p) (z : ℚ_[p.val]) := by simp
  rw [this, norm_algebraMap']
  exact Padic.norm_int_le_one z

private lemma cp_norm_p_eq : ‖(p.val : Conjectures.Bsd.SeedPlace.Cp p)‖ = (p.val : ℝ)⁻¹ := by
  rw [cp_norm_natCast_eq]
  exact Padic.norm_p

private lemma cp_norm_p_lt_one : ‖(p.val : Conjectures.Bsd.SeedPlace.Cp p)‖ < 1 := by
  rw [cp_norm_natCast_eq]
  exact Padic.norm_p_lt_one

private lemma norm_emb_int_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨f, hf_monic, hf_eval⟩ := x.2
  have hdeg_pos : 0 < f.natDegree := by
    by_contra h0
    have hdeg0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hf1 : f = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hlc : f.leadingCoeff = 1 := hf_monic.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg0] at hlc
      simp [hlc]
    simp [hf1] at hf_eval
  have hev : Polynomial.eval₂ (Int.castRingHom (Cp p)) (v x) f = 0 := by
    have h1 := congr_arg v hf_eval
    simp only [map_zero] at h1
    rw [Polynomial.hom_eval₂] at h1
    convert h1 using 1
    · congr 1
      ext z
      simp
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hf_monic.coeff_natDegree,
    map_one, one_mul] at hev
  have hpow_eq : v x ^ f.natDegree =
      - ∑ i ∈ Finset.range f.natDegree, (f.coeff i : Cp p) * v x ^ i :=
    eq_neg_of_add_eq_zero_right hev
  have hnorm_sum : ‖∑ i ∈ Finset.range f.natDegree, (f.coeff i : Cp p) * v x ^ i‖ <
      ‖v x‖ ^ f.natDegree := by
    have hle : ∀ i ∈ Finset.range f.natDegree,
        ‖(f.coeff i : Cp p) * v x ^ i‖ < ‖v x‖ ^ f.natDegree := by
      intro i hi
      rw [Finset.mem_range] at hi
      calc ‖(f.coeff i : Cp p) * v x ^ i‖
          = ‖(f.coeff i : Cp p)‖ * ‖v x‖ ^ i := by rw [norm_mul, norm_pow]
        _ ≤ 1 * ‖v x‖ ^ i := by gcongr; exact cp_norm_intCast_le_one _
        _ = ‖v x‖ ^ i := one_mul _
        _ < ‖v x‖ ^ f.natDegree := pow_lt_pow_right₀ hgt hi
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range f.natDegree)
      (fun i => ‖(f.coeff i : Cp p) * v x ^ i‖) ⟨0, Finset.mem_range.mpr hdeg_pos⟩
    calc ‖∑ i ∈ Finset.range f.natDegree, (f.coeff i : Cp p) * v x ^ i‖
        ≤ ‖(f.coeff i : Cp p) * v x ^ i‖ :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax
      _ < ‖v x‖ ^ f.natDegree := hle i hi
  have : ‖v x‖ ^ f.natDegree < ‖v x‖ ^ f.natDegree := by
    calc ‖v x‖ ^ f.natDegree
        = ‖v x ^ f.natDegree‖ := (norm_pow _ _).symm
      _ = ‖∑ i ∈ Finset.range f.natDegree, (f.coeff i : Cp p) * v x ^ i‖ := by
            rw [hpow_eq, norm_neg]
      _ < ‖v x‖ ^ f.natDegree := hnorm_sum
  exact lt_irrefl _ this

private def primeOfEmb (v : FinEmb K p) : Ideal (𝓞 K) :=
  ⟨⟨⟨{x | ‖v x‖ < 1}, fun {a b} ha hb => by
    change ‖v (a.1 + b.1)‖ < 1
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)⟩,
    by change ‖v ((0 : 𝓞 K) : K)‖ < 1; simp⟩,
    fun r a ha => by
    change ‖v (r.1 * a.1)‖ < 1
    rw [map_mul, norm_mul]
    calc ‖v r‖ * ‖v a‖
        ≤ 1 * ‖v a‖ := by gcongr; exact norm_emb_int_le_one v r
      _ = ‖v a‖ := one_mul _
      _ < 1 := ha⟩

private lemma mem_primeOfEmb_iff (v : FinEmb K p) (x : 𝓞 K) :
    x ∈ primeOfEmb v ↔ ‖v x‖ < 1 := Iff.rfl

private lemma norm_eq_one_iff_notMem (v : FinEmb K p) (x : 𝓞 K) :
    ‖v x‖ = 1 ↔ x ∉ primeOfEmb v := by
  rw [mem_primeOfEmb_iff, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (norm_emb_int_le_one v x) h⟩

private lemma primeOfEmb_isPrime (v : FinEmb K p) : (primeOfEmb v).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 K) ∈ primeOfEmb v := htop ▸ Submodule.mem_top
    rw [mem_primeOfEmb_iff] at h1
    simp at h1
  · intro a b hab
    rw [mem_primeOfEmb_iff] at hab
    change ‖v (a.1 * b.1)‖ < 1 at hab
    rw [map_mul, norm_mul] at hab
    rw [mem_primeOfEmb_iff, mem_primeOfEmb_iff]
    by_contra h
    push Not at h
    have : 1 ≤ ‖v a‖ * ‖v b‖ := one_le_mul_of_one_le_of_one_le h.1 h.2
    exact not_lt_of_ge this hab

private lemma primeOfEmb_ne_bot (v : FinEmb K p) : primeOfEmb v ≠ ⊥ := by
  intro hbot
  have hp_mem : (p.val : 𝓞 K) ∈ primeOfEmb v := by
    rw [mem_primeOfEmb_iff]
    have : v ((p.val : 𝓞 K) : K) = (p.val : Cp p) := by simp
    rw [this]
    exact cp_norm_p_lt_one
  rw [hbot, Ideal.mem_bot] at hp_mem
  have : (p.val : K) = 0 := congr_arg Subtype.val hp_mem
  exact p.property.ne_zero (Nat.cast_eq_zero.mp this)

private lemma primeOfEmb_under_int (v : FinEmb K p) :
    (primeOfEmb v).under ℤ = Ideal.span {(p.val : ℤ)} := by
  have hp_prime : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have hmax : (Ideal.span {(p.val : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
  have hle : Ideal.span {(p.val : ℤ)} ≤ (primeOfEmb v).under ℤ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, mem_primeOfEmb_iff]
    have : v ((algebraMap ℤ (𝓞 K) (p.val : ℤ)) : K) = (p.val : Cp p) := by simp
    rw [this]
    exact cp_norm_p_lt_one
  have hne_top : (primeOfEmb v).under ℤ ≠ ⊤ := by
    intro htop
    have : (1 : ℤ) ∈ (primeOfEmb v).under ℤ := htop ▸ Submodule.mem_top
    rw [Ideal.mem_comap, map_one, mem_primeOfEmb_iff] at this
    simp at this
  exact (hmax.eq_of_le hne_top hle).symm

private lemma norm_le_one_of_valuation_le_one (v : FinEmb K p) {y : K}
    (hy : (⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩ :
      HeightOneSpectrum (𝓞 K)).valuation K y ≤ 1) : ‖v y‖ ≤ 1 := by
  let w : HeightOneSpectrum (𝓞 K) := ⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩
  obtain ⟨n, ⟨d, hd⟩, h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq y
  have hd_not : d ∉ primeOfEmb v := hd
  have hd_norm : ‖v d‖ = 1 := (norm_eq_one_iff_notMem v d).mpr hd_not
  have hd_val : w.intValuation d = 1 := (w.intValuation_eq_one_iff).mpr hd_not
  rcases h with h | h
  · have hmul : ‖v y‖ * ‖v d‖ = ‖v n‖ := by
      calc ‖v y‖ * ‖v d‖ = ‖v y * v d‖ := (norm_mul _ _).symm
        _ = ‖v (y * (d : K))‖ := by rw [map_mul]
        _ = ‖v (n : K)‖ := by rw [h]
    rw [hd_norm, mul_one] at hmul
    rw [hmul]
    exact norm_emb_int_le_one v n
  · have hval_mul : w.valuation K y * w.intValuation n = 1 := by
      calc w.valuation K y * w.intValuation n
          = w.valuation K y * w.valuation K (n : K) := by
              rw [HeightOneSpectrum.valuation_of_algebraMap]
        _ = w.valuation K (y * (n : K)) := (map_mul _ _ _).symm
        _ = w.valuation K (d : K) := by rw [h]
        _ = w.intValuation d := HeightOneSpectrum.valuation_of_algebraMap w d
        _ = 1 := hd_val
    have hn_val_le : w.intValuation n ≤ 1 := w.intValuation_le_one n
    have hn_val_one : w.intValuation n = 1 := by
      by_contra hne
      have hlt : w.intValuation n < 1 := lt_of_le_of_ne hn_val_le hne
      have : w.valuation K y * w.intValuation n < 1 :=
        calc w.valuation K y * w.intValuation n
            ≤ 1 * w.intValuation n := by gcongr
          _ = w.intValuation n := one_mul _
          _ < 1 := hlt
      exact ne_of_lt this hval_mul
    have hn_not : n ∉ primeOfEmb v := (w.intValuation_eq_one_iff).mp hn_val_one
    have hn_norm : ‖v n‖ = 1 := (norm_eq_one_iff_notMem v n).mpr hn_not
    have hmul : ‖v y‖ * ‖v n‖ = ‖v d‖ := by
      calc ‖v y‖ * ‖v n‖ = ‖v y * v n‖ := (norm_mul _ _).symm
        _ = ‖v (y * (n : K))‖ := by rw [map_mul]
        _ = ‖v (d : K)‖ := by rw [h]
    rw [hn_norm, hd_norm, mul_one] at hmul
    exact hmul.le

private lemma norm_eq_of_intValuation_eq (v : FinEmb K p) {a b : 𝓞 K}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : (⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩ :
      HeightOneSpectrum (𝓞 K)).intValuation a =
      (⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩ :
      HeightOneSpectrum (𝓞 K)).intValuation b) :
    ‖v a‖ = ‖v b‖ := by
  let w : HeightOneSpectrum (𝓞 K) := ⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩
  have hvb_ne : w.valuation K (b : K) ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact fun h0 => hb (Subtype.ext h0)
  have hveq : w.valuation K (a : K) = w.valuation K (b : K) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    exact hval
  have h1 : ‖v ((a : K) / (b : K))‖ ≤ 1 :=
    norm_le_one_of_valuation_le_one v (by rw [map_div₀, hveq, div_self hvb_ne])
  have h2 : ‖v ((b : K) / (a : K))‖ ≤ 1 :=
    norm_le_one_of_valuation_le_one v (by rw [map_div₀, hveq, div_self hvb_ne])
  have hna_pos : 0 < ‖v (a : K)‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr (fun h0 => ha (Subtype.ext h0)))
  have hnb_pos : 0 < ‖v (b : K)‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr (fun h0 => hb (Subtype.ext h0)))
  rw [map_div₀, norm_div] at h1 h2
  exact le_antisymm ((div_le_one hnb_pos).mp h1) ((div_le_one hna_pos).mp h2)

end Helpers

theorem Conjectures.Goldbach.BsdClosurePlaceExistsUniformInt : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} (v : Conjectures.Bsd.SeedPlace.FinEmb K p), ∃ x : NumberField.RingOfIntegers K, ‖v x‖ = Real.exp (-Real.log (p.val : ℝ) / ((Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) : ℝ))) := by
  classical
  intro K _ _ _ p v
  let : MulSemiringAction Gal(K/ℚ) (NumberField.RingOfIntegers K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (NumberField.RingOfIntegers K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (NumberField.RingOfIntegers K) := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (NumberField.RingOfIntegers K) ℚ K
  set 𝔭 : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  set e : ℕ := 𝔭.ramificationIdxIn (NumberField.RingOfIntegers K)
  have hp_prime : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have hp_ne_bot : 𝔭 ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast p.property.ne_zero
  have : 𝔭.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
  have : 𝔭.IsPrime := inferInstance
  have hpO_eq : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) 𝔭 = Ideal.span {(p.val : NumberField.RingOfIntegers K)} := by
    rw [Ideal.map_span]
    simp
  have hpO_ne_bot : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) 𝔭 ≠ ⊥ := by
    rw [hpO_eq, ne_eq, Ideal.span_singleton_eq_bot]
    intro h0
    have : (p.val : K) = 0 := congr_arg Subtype.val h0
    exact p.property.ne_zero (Nat.cast_eq_zero.mp this)
  have hpO_ne_zero : (p.val : NumberField.RingOfIntegers K) ≠ 0 := by
    intro h0
    have : (p.val : K) = 0 := congr_arg Subtype.val h0
    exact p.property.ne_zero (Nat.cast_eq_zero.mp this)
  set P : Ideal (NumberField.RingOfIntegers K) := primeOfEmb v
  have hPprime : P.IsPrime := primeOfEmb_isPrime v
  have hPne : P ≠ ⊥ := primeOfEmb_ne_bot v
  have hPover : P.LiesOver 𝔭 := ⟨(primeOfEmb_under_int v).symm⟩
  have hlt : P ^ 2 < P := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) ?_
    intro heq
    have hcount : (UniqueFactorizationMonoid.normalizedFactors (P ^ 2)).count P =
        (UniqueFactorizationMonoid.normalizedFactors P).count P := by rw [heq]
    have hPirr : Irreducible P := (Ideal.prime_of_isPrime hPne hPprime).irreducible
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr,
      normalize_eq, Multiset.nsmul_singleton, Multiset.count_replicate_self,
      Multiset.count_singleton_self] at hcount
    omega
  obtain ⟨x, hx_mem, hx_not⟩ := IsConcreteLE.exists_of_lt hlt
  refine ⟨x, ?_⟩
  have hx_ne : x ≠ 0 := fun h0 => hx_not (h0 ▸ (P ^ 2).zero_mem)
  let w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) := ⟨P, hPprime, hPne⟩
  have hval_x : w.intValuation x = WithZero.exp (-1 : ℤ) := by
    rw [w.intValuation_eq_exp_neg_multiplicity hx_ne]
    have h1 : P ^ 1 ∣ Ideal.span {x} := by
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hx_mem
    have h2 : ¬ P ^ 2 ∣ Ideal.span {x} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hx_not
    have hmult : multiplicity w.asIdeal (Ideal.span {x}) = 1 :=
      multiplicity_eq_of_dvd_of_not_dvd h1 h2
    rw [hmult]
    simp
  have hval_p : w.intValuation (p.val : NumberField.RingOfIntegers K) = WithZero.exp (-(e : ℤ)) := by
    rw [w.intValuation_eq_exp_neg_multiplicity hpO_ne_zero]
    have hmult_p : multiplicity w.asIdeal (Ideal.span {(p.val : NumberField.RingOfIntegers K)}) = e := by
      rw [← hpO_eq]
      dsimp only [e]
      rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 P Gal(K/ℚ),
        ← Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 P hp_ne_bot,
        Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hpO_ne_bot hPprime]
    rw [hmult_p]
  have hval_xe : w.intValuation (x ^ e) = w.intValuation (p.val : NumberField.RingOfIntegers K) := by
    rw [map_pow, hval_x, hval_p, ← WithZero.exp_nsmul]
    simp
  have hnorm_pow : ‖v x‖ ^ e = (p.val : ℝ)⁻¹ := by
    calc ‖v x‖ ^ e
        = ‖v (x ^ e : NumberField.RingOfIntegers K)‖ := by rw [← norm_pow]; simp
      _ = ‖v ((p.val : NumberField.RingOfIntegers K) : K)‖ := norm_eq_of_intValuation_eq v (pow_ne_zero e hx_ne) hpO_ne_zero hval_xe
      _ = ‖(p.val : Conjectures.Bsd.SeedPlace.Cp p)‖ := by simp
      _ = (p.val : ℝ)⁻¹ := cp_norm_p_eq
  have he_pos : 0 < e := by
    have hle : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) 𝔭 ≤ P :=
      Ideal.map_le_of_le_comap (P.over_def 𝔭).le
    have hdvd : P ∣ Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) 𝔭 := Ideal.dvd_iff_le.mpr hle
    have hPirr : Irreducible P := (Ideal.prime_of_isPrime hPne hPprime).irreducible
    have hmem_nf : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) 𝔭) := by
      have := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hPirr.ne_zero hpO_ne_bot).mp hdvd
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hPirr, normalize_eq] at this
      exact Multiset.singleton_le.mp this
    have hcount_pos : 0 < (UniqueFactorizationMonoid.normalizedFactors (Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) 𝔭)).count P :=
      Multiset.count_pos.mpr hmem_nf
    dsimp only [e]
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 P Gal(K/ℚ),
      ← Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 P hp_ne_bot,
      Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hpO_ne_bot hPprime hPne]
    exact hcount_pos
  have hnorm_pos : 0 < ‖v x‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr (fun h0 => hx_ne (Subtype.ext h0)))
  have hlog : (e : ℝ) * Real.log ‖v x‖ = -Real.log (p.val : ℝ) := by
    have := congr_arg Real.log hnorm_pow
    rwa [Real.log_pow, Real.log_inv] at this
  have hlog_eq : Real.log ‖v x‖ = -Real.log (p.val : ℝ) / (e : ℝ) := by
    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    field_simp [he_ne]
    linarith
  rw [← hlog_eq, Real.exp_log hnorm_pos]
