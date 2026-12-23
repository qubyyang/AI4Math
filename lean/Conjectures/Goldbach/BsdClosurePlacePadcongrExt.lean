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
  ⟨⟨⟨{x | ‖v x‖ < 1}, by
    intro a b ha hb
    change ‖v (a.1 + b.1)‖ < 1
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)⟩, by
    change ‖v ((0 : 𝓞 K) : K)‖ < 1
    simp⟩, by
    intro r a ha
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

private lemma exists_div_notMem (v : FinEmb K p) {x : K} (hx : ‖v x‖ ≤ 1) :
    ∃ r s : 𝓞 K, s ∉ primeOfEmb v ∧ x = (r : K) / (s : K) := by
  let spec : HeightOneSpectrum (𝓞 K) := ⟨primeOfEmb v, primeOfEmb_isPrime v, primeOfEmb_ne_bot v⟩
  obtain ⟨n, ⟨d, hd⟩, h⟩ := spec.exists_primeCompl_mul_eq_or_mul_eq x
  have hd_not : d ∉ primeOfEmb v := hd
  have hd_norm : ‖v d‖ = 1 := (norm_eq_one_iff_notMem v d).mpr hd_not
  have hd_ne : (d : K) ≠ 0 := by
    intro h0
    have : ‖v d‖ = 0 := by simp [h0]
    linarith
  rcases h with h | h
  · refine ⟨n, d, hd_not, ?_⟩
    exact (eq_div_iff hd_ne).mpr h
  · have hn_norm : ‖v n‖ = 1 := by
      have hmul : ‖v x‖ * ‖v n‖ = 1 := by
        calc ‖v x‖ * ‖v n‖
            = ‖v x * v n‖ := (norm_mul _ _).symm
          _ = ‖v (x * n)‖ := by rw [map_mul]
          _ = ‖v d‖ := by rw [h]
          _ = 1 := hd_norm
      have hn_le : ‖v n‖ ≤ 1 := norm_emb_int_le_one v n
      nlinarith [norm_nonneg (v x), norm_nonneg (v n)]
    have hn_not : n ∉ primeOfEmb v := (norm_eq_one_iff_notMem v n).mp hn_norm
    have hn_ne : (n : K) ≠ 0 := by
      intro h0
      have : ‖v n‖ = 0 := by simp [h0]
      linarith
    refine ⟨d, n, hn_not, ?_⟩
    exact (eq_div_iff hn_ne).mpr h

end Helpers

theorem Conjectures.Goldbach.BsdClosurePlacePadcongrExt : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {v w : Conjectures.Bsd.SeedPlace.FinEmb K p} {n : ℕ}, n ≠ 0 → (∀ x : NumberField.RingOfIntegers K, ‖w x - v x ^ n‖ < 1) → ∀ (x : K), ‖v x‖ ≤ 1 → ‖w x - v x ^ n‖ < 1) := by
  classical
  intro K _ _ p v w n _ h x hx
  obtain ⟨r, s, hs, rfl⟩ := exists_div_notMem v hx
  have hr_cong : ‖w r - v r ^ n‖ < 1 := h r
  have hs_cong : ‖w s - v s ^ n‖ < 1 := h s
  have hs_norm : ‖v s‖ = 1 := (norm_eq_one_iff_notMem v s).mpr hs
  have hws_norm : ‖w s‖ = 1 := by
    have hpow_norm : ‖v s ^ n‖ = 1 := by rw [norm_pow, hs_norm, one_pow]
    have hlt : ‖w s - v s ^ n‖ < ‖v s ^ n‖ := by rwa [hpow_norm]
    have heq : w s = (w s - v s ^ n) + v s ^ n := by ring
    rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)]
    rw [max_eq_right hlt.le, hpow_norm]
  have hvs_ne : v s ≠ 0 := by intro h0; simp [h0] at hs_norm
  have hws_ne : w s ≠ 0 := by intro h0; simp [h0] at hws_norm
  have hr_le : ‖v r‖ ≤ 1 := norm_emb_int_le_one v r
  have hnum_lt : ‖(w r - v r ^ n) * v s ^ n - v r ^ n * (w s - v s ^ n)‖ < 1 := by
    have h1 : ‖(w r - v r ^ n) * v s ^ n‖ < 1 := by
      rw [norm_mul, norm_pow, hs_norm, one_pow, mul_one]
      exact hr_cong
    have h2 : ‖v r ^ n * (w s - v s ^ n)‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖v r‖ ^ n * ‖w s - v s ^ n‖
          ≤ 1 * ‖w s - v s ^ n‖ := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) hr_le
        _ = ‖w s - v s ^ n‖ := one_mul _
        _ < 1 := hs_cong
    calc ‖(w r - v r ^ n) * v s ^ n - v r ^ n * (w s - v s ^ n)‖
        ≤ max ‖(w r - v r ^ n) * v s ^ n‖ ‖v r ^ n * (w s - v s ^ n)‖ := by
          rw [sub_eq_add_neg]
          simpa [norm_neg] using IsUltrametricDist.norm_add_le_max
            ((w r - v r ^ n) * v s ^ n) (-(v r ^ n * (w s - v s ^ n)))
      _ < 1 := max_lt h1 h2
  have hident : w ((r : K) / (s : K)) - v ((r : K) / (s : K)) ^ n =
      ((w r - v r ^ n) * v s ^ n - v r ^ n * (w s - v s ^ n)) / (w s * v s ^ n) := by
    rw [map_div₀, map_div₀, div_pow]
    field_simp [hvs_ne, hws_ne]
    ring
  rw [hident, norm_div, norm_mul, norm_pow, hws_norm, hs_norm, one_pow, one_mul, div_one]
  exact hnum_lt
