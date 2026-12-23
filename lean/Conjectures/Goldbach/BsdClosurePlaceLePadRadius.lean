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

private lemma cp_norm_p_eq : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ := by
  rw [cp_norm_natCast_eq]
  exact Padic.norm_p

private lemma cp_norm_p_lt_one : ‖(p.val : Cp p)‖ < 1 := by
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

private lemma primeOfEmb_isMaximal (v : FinEmb K p) : (primeOfEmb v).IsMaximal :=
  (primeOfEmb_isPrime v).isMaximal (primeOfEmb_ne_bot v)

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

private lemma norm_lt_one_iff_val_lt_one (v : FinEmb K p) (x : K) :
    let w : HeightOneSpectrum (𝓞 K) := ⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩
    ‖v x‖ < 1 ↔ w.valuation K x < 1 := by
  intro w
  obtain ⟨n, ⟨d, hd⟩, h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq x
  have hd_not : d ∉ primeOfEmb v := hd
  have hd_norm : ‖v d‖ = 1 := (norm_eq_one_iff_notMem v d).mpr hd_not
  have hd_val : w.valuation K d = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr hd_not
  have hn_iff : ‖v n‖ < 1 ↔ w.valuation K n < 1 := by
    rw [← mem_primeOfEmb_iff v n,
      HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) w]
  rcases h with h | h
  · have hnorm : ‖v x‖ = ‖v n‖ := by
      have : ‖v x‖ * ‖v d‖ = ‖v n‖ := by rw [← norm_mul, ← map_mul, h]
      rwa [hd_norm, mul_one] at this
    have hval : w.valuation K x = w.valuation K n := by
      have : w.valuation K x * w.valuation K d = w.valuation K n := by
        rw [← map_mul, h]
      rwa [hd_val, mul_one] at this
    rw [hnorm, hval]
    exact hn_iff
  · have hnorm_mul : ‖v x‖ * ‖v n‖ = 1 := by
      rw [← norm_mul, ← map_mul, h, hd_norm]
    have hval_mul : w.valuation K x * w.valuation K n = 1 := by
      rw [← map_mul, h, hd_val]
    have hn_le_norm : ‖v n‖ ≤ 1 := norm_emb_int_le_one v n
    have hn_le_val : w.valuation K n ≤ 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact w.intValuation_le_one n
    constructor
    · intro hx
      exfalso
      have : ‖v x‖ * ‖v n‖ < 1 := by
        calc ‖v x‖ * ‖v n‖
            ≤ ‖v x‖ * 1 := by gcongr
          _ = ‖v x‖ := mul_one _
          _ < 1 := hx
      linarith
    · intro hx
      exfalso
      have : w.valuation K x * w.valuation K n < 1 := by
        calc w.valuation K x * w.valuation K n
            ≤ w.valuation K x * 1 := by gcongr
          _ = w.valuation K x := mul_one _
          _ < 1 := hx
      exact ne_of_lt this hval_mul

private lemma val_le_one_imp_norm_le_one (v : FinEmb K p) (x : K) :
    let w : HeightOneSpectrum (𝓞 K) := ⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩
    w.valuation K x ≤ 1 → ‖v x‖ ≤ 1 := by
  intro w hx
  by_contra hgt
  push Not at hgt
  have hinv_lt : ‖v x⁻¹‖ < 1 := by
    rw [map_inv₀, norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt
  have hval_inv_lt : w.valuation K x⁻¹ < 1 := (norm_lt_one_iff_val_lt_one v x⁻¹).mp hinv_lt
  rw [map_inv₀] at hval_inv_lt
  have hx_ne : w.valuation K x ≠ 0 := by
    have hx0 : x ≠ 0 := by
      intro h0
      simp [h0] at hgt
      linarith
    exact (Valuation.ne_zero_iff _).mpr hx0
  have : 1 < w.valuation K x := by
    rw [inv_lt_one_iff₀] at hval_inv_lt
    exact hval_inv_lt.resolve_left (by simp [hx_ne])
  exact not_lt_of_ge hx this

end Helpers

theorem Conjectures.Goldbach.BsdClosurePlaceLePadRadius : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes} (v : Conjectures.Bsd.SeedPlace.FinEmb K p) {x : K}, ‖v x‖ < 1 → ‖v x‖ ≤ Real.exp (-Real.log (p.val : ℝ) / (((Ideal.span {(p.val : ℤ)} : Ideal ℤ).ramificationIdxIn (NumberField.RingOfIntegers K) : ℕ) : ℝ))) := by
  classical
  intro K _ _ _ p v x hx
  by_cases hx0 : x = 0
  · simp [hx0, (Real.exp_pos _).le]
  let : MulSemiringAction Gal(K/ℚ) (NumberField.RingOfIntegers K) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ K (NumberField.RingOfIntegers K)
  have : IsGaloisGroup Gal(K/ℚ) ℤ (NumberField.RingOfIntegers K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (NumberField.RingOfIntegers K) ℚ K
  set P : Ideal (NumberField.RingOfIntegers K) := primeOfEmb v
  set 𝔭 : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  set e : ℕ := 𝔭.ramificationIdxIn (NumberField.RingOfIntegers K)
  let w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) :=
    ⟨P, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩
  have hp_prime : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
  have : P.IsPrime := primeOfEmb_isPrime v
  have : P.IsMaximal := primeOfEmb_isMaximal v
  have : 𝔭.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
  have : 𝔭.IsPrime := inferInstance
  have : P.LiesOver 𝔭 := ⟨(primeOfEmb_under_int v).symm⟩
  have hram_eq : e = P.ramificationIdx ℤ :=
    Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭 P Gal(K/ℚ)
  have hp_ne_K : (p.val : K) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hp_int_ne : (p.val : NumberField.RingOfIntegers K) ≠ 0 := by
    intro h0
    exact hp_ne_K (congr_arg Subtype.val h0)
  have hp_map_ne_bot : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) 𝔭 ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, ne_eq, Ideal.span_singleton_eq_bot]
    simpa using hp_int_ne
  have hp_mult_eq : multiplicity P
      (Ideal.span {(p.val : NumberField.RingOfIntegers K)}) = e := by
    have h1 := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity 𝔭 P hp_map_ne_bot
    rw [← hram_eq, Ideal.map_span, Set.image_singleton] at h1
    simpa using h1.symm
  have hp_val_eq : w.valuation K (p.val : K) = WithZero.exp (-(e : ℤ)) := by
    have h1 : w.valuation K (p.val : K) =
        w.intValuation (p.val : NumberField.RingOfIntegers K) := by
      simpa using w.valuation_of_algebraMap (K := K) (p.val : NumberField.RingOfIntegers K)
    rw [h1, w.intValuation_eq_exp_neg_multiplicity hp_int_ne]
    simp [w, hp_mult_eq]
  have he_pos : 0 < e := by
    have hp_lt : w.valuation K (p.val : K) < 1 :=
      (norm_lt_one_iff_val_lt_one v (p.val : K)).mp (by
        have : v (p.val : K) = (p.val : Conjectures.Bsd.SeedPlace.Cp p) := map_natCast v p.val
        rw [this]; exact cp_norm_p_lt_one)
    rw [hp_val_eq, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hp_lt
    omega
  have hp_val_ne : w.valuation K (p.val : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp_ne_K
  have hp_log : WithZero.log (w.valuation K (p.val : K)) = -(e : ℤ) := by
    rw [hp_val_eq, WithZero.log_exp]
  have hx_val_lt : w.valuation K x < 1 := (norm_lt_one_iff_val_lt_one v x).mp hx
  have hx_val_ne : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
  have hx_log : WithZero.log (w.valuation K x) ≤ -1 := by
    have hlt : WithZero.log (w.valuation K x) < 0 := by
      simpa using (WithZero.log_lt_log hx_val_ne one_ne_zero).mpr hx_val_lt
    omega
  have hdiv_val_le : w.valuation K (x ^ e / (p.val : K)) ≤ 1 := by
    have hpow_ne : w.valuation K (x ^ e) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (pow_ne_zero e hx0)
    have hne : w.valuation K (x ^ e / (p.val : K)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero (pow_ne_zero e hx0) hp_ne_K)
    rw [← WithZero.exp_log hne, ← WithZero.exp_zero]
    apply WithZero.exp_le_exp.mpr
    rw [map_div₀, WithZero.log_div hpow_ne hp_val_ne, map_pow, WithZero.log_pow, nsmul_eq_mul,
      hp_log]
    nlinarith
  have hdiv_norm_le : ‖v (x ^ e / (p.val : K))‖ ≤ 1 :=
    val_le_one_imp_norm_le_one v (x ^ e / (p.val : K)) hdiv_val_le
  have hvp_eq : ‖v (p.val : K)‖ = (p.val : ℝ)⁻¹ := by
    have : v (p.val : K) = (p.val : Conjectures.Bsd.SeedPlace.Cp p) := map_natCast v p.val
    rw [this, cp_norm_p_eq]
  rw [map_div₀, norm_div, map_pow, norm_pow, hvp_eq] at hdiv_norm_le
  have hp_inv_pos : (0 : ℝ) < (p.val : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr p.property.pos)
  have hpow_le : ‖v x‖ ^ e ≤ (p.val : ℝ)⁻¹ := (div_le_one hp_inv_pos).mp hdiv_norm_le
  have hvx_pos : 0 < ‖v x‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr hx0)
  have hlog_le : (e : ℝ) * Real.log ‖v x‖ ≤ -Real.log (p.val : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hvx_pos e) hpow_le
    rwa [Real.log_pow, Real.log_inv] at h1
  have he_real_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
  have hlog_div : Real.log ‖v x‖ ≤ -Real.log (p.val : ℝ) / (e : ℝ) :=
    (le_div_iff₀' he_real_pos).mpr hlog_le
  calc ‖v x‖
      = Real.exp (Real.log ‖v x‖) := (Real.exp_log hvx_pos).symm
    _ ≤ Real.exp (-Real.log (p.val : ℝ) / (e : ℝ)) := Real.exp_le_exp.mpr hlog_div
