import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceDiscrLb : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} (a : ℚ), (∀ y : K, (∀ x : NumberField.RingOfIntegers K, ‖(Algebra.trace ℚ K ((x : K) * y) : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) → ∀ v : Conjectures.Bsd.SeedPlace.FinEmb K p, ‖v (a • y)‖ ≤ 1) → ‖(a : Conjectures.Bsd.SeedPlace.Cp p)‖ ^ Module.finrank ℚ K ≤ ‖(NumberField.discr K : Conjectures.Bsd.SeedPlace.Cp p)‖) := by
  classical
  intro K _ _ p a ha
  let := Conjectures.Bsd.SeedPlace.primeFact p
  let Cp := Conjectures.Bsd.SeedPlace.Cp p
  let 𝒪 := NumberField.RingOfIntegers K
  let D : Ideal 𝒪 := differentIdeal ℤ 𝒪
  have hD_ne : D ≠ ⊥ := differentIdeal_ne_bot
  have hD_abs : D.absNorm = (NumberField.discr K).natAbs :=
    NumberField.absNorm_differentIdeal K 𝒪
  have hp_int_norm_le : ∀ m : ℤ, ‖(m : Cp)‖ ≤ 1 := fun m => by
    have h : (m : Cp) = ((m : ℚ_[p.val]) : Cp) := (map_intCast (algebraMap ℚ_[p.val] Cp) m).symm
    rw [h, PadicComplex.norm_extends']
    exact Padic.norm_int_le_one m
  have hp_lt_one : ‖(p.val : Cp)‖ < 1 := by
    have h : (p.val : Cp) = ((p.val : ℚ_[p.val]) : Cp) := (map_natCast (algebraMap ℚ_[p.val] Cp) p.val).symm
    rw [h, PadicComplex.norm_extends']
    exact Padic.norm_p_lt_one
  have hp_nat_norm_one : ∀ n : ℕ, ¬ p.val ∣ n → ‖(n : Cp)‖ = 1 := fun n hn => by
    have h : (n : Cp) = ((n : ℚ_[p.val]) : Cp) := (map_natCast (algebraMap ℚ_[p.val] Cp) n).symm
    rw [h, PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr hn
  have hnorm_int_emb : ∀ (u : 𝒪) (v : Conjectures.Bsd.SeedPlace.FinEmb K p), ‖v (u : K)‖ ≤ 1 := by
    intro u v
    by_contra hgt
    push Not at hgt
    have hint : IsIntegral ℤ u := Algebra.IsIntegral.isIntegral u
    obtain ⟨g, hg_monic, hg_eval⟩ := hint
    have hgeval : Polynomial.eval₂ (Int.castRingHom Cp) (v (u : K)) g = 0 := by
      have h1 : Polynomial.eval₂ (Int.castRingHom K) (u : K) g = 0 := by
        have hcomp : (algebraMap 𝒪 K).comp (algebraMap ℤ 𝒪) = Int.castRingHom K := by
          ext; simp
        have := congrArg (algebraMap 𝒪 K) hg_eval
        rw [Polynomial.hom_eval₂, hcomp, map_zero] at this
        exact this
      have hcomp2 : v.comp (Int.castRingHom K) = Int.castRingHom Cp := by
        ext; simp
      have h2 := congrArg v h1
      rw [Polynomial.hom_eval₂, hcomp2, map_zero] at h2
      exact h2
    set d := g.natDegree
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
      have hg1 : g = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
        have := hg_monic.leadingCoeff
        rw [Polynomial.leadingCoeff, show g.natDegree = 0 from hd] at this
        simp [this]
      rw [hg1, Polynomial.eval₂_one] at hgeval
      exact one_ne_zero hgeval
    have hsplit : (v (u : K)) ^ d +
        ∑ i ∈ Finset.range d, (g.coeff i : Cp) * (v (u : K)) ^ i = 0 := by
      rw [← hgeval, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hg_monic.coeff_natDegree]
      simp only [map_one, one_mul, Int.coe_castRingHom]
      ring
    have heq : (v (u : K)) ^ d = - ∑ i ∈ Finset.range d, (g.coeff i : Cp) * (v (u : K)) ^ i :=
      eq_neg_of_add_eq_zero_left hsplit
    have hle : ‖(v (u : K)) ^ d‖ ≤ ‖v (u : K)‖ ^ (d - 1) := by
      rw [heq, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg (norm_nonneg _) _) fun i hi => ?_
      have hi_le : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow]
      calc ‖(g.coeff i : Cp)‖ * ‖v (u : K)‖ ^ i
          ≤ 1 * ‖v (u : K)‖ ^ i :=
            mul_le_mul_of_nonneg_right (hp_int_norm_le _) (pow_nonneg (norm_nonneg _) _)
        _ = ‖v (u : K)‖ ^ i := one_mul _
        _ ≤ ‖v (u : K)‖ ^ (d - 1) := pow_le_pow_right₀ hgt.le hi_le
    rw [norm_pow] at hle
    have hstrict : ‖v (u : K)‖ ^ (d - 1) < ‖v (u : K)‖ ^ d :=
      pow_lt_pow_right₀ hgt (Nat.sub_lt hd_pos one_pos)
    exact not_lt_of_ge hle hstrict
  have hAssoc_eq : ∀ {I J : Ideal 𝒪}, Associated I J → I = J := by
    intro I J ⟨u, hu⟩
    have hle : (u : Ideal 𝒪) * (↑u⁻¹ : Ideal 𝒪) ≤ (u : Ideal 𝒪) :=
      Submodule.mul_le.mpr fun a ha b _ => Ideal.mul_mem_right b _ ha
    have hmul : (u : Ideal 𝒪) * (↑u⁻¹ : Ideal 𝒪) = ⊤ := by
      change (↑(u * u⁻¹) : Ideal 𝒪) = ⊤
      rw [mul_inv_cancel]
      exact Ideal.one_eq_top
    have hu_top : (u : Ideal 𝒪) = ⊤ := eq_top_iff.mpr (hmul ▸ hle)
    rw [← hu, hu_top, ← Ideal.one_eq_top, mul_one]
  let P : Ideal 𝒪 := Ideal.span {(p.val : 𝒪)}
  have hP_ne : P ≠ ⊥ := by
    intro h
    have hp0 : (p.val : 𝒪) = 0 := Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _))
    exact p.property.ne_zero (Nat.cast_eq_zero.mp hp0)
  have hP_ne_top : P ≠ ⊤ := by
    intro h
    have h1 : (1 : 𝒪) ∈ P := h.symm ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1
    have hn := congrArg (Algebra.norm ℤ) hr
    rw [map_one, map_mul, Algebra.norm_natCast] at hn
    have hdvd : p.val ^ Module.finrank ℤ 𝒪 ∣ 1 := by
      refine ⟨(Algebra.norm ℤ r).natAbs, ?_⟩
      have := congrArg Int.natAbs hn
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hfr_pos : 0 < Module.finrank ℤ 𝒪 := by
      have : Module.finrank ℤ 𝒪 = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K
      rw [this]
      exact Module.finrank_pos
    have hpow : p.val ^ Module.finrank ℤ 𝒪 = 1 := Nat.dvd_one.mp hdvd
    have hlt : 1 < p.val ^ Module.finrank ℤ 𝒪 := one_lt_pow₀ p.property.one_lt hfr_pos.ne'
    exact hlt.ne' hpow
  let fD := UniqueFactorizationMonoid.normalizedFactors D
  let fP := UniqueFactorizationMonoid.normalizedFactors P
  let S : Finset (Ideal 𝒪) := fD.toFinset ∪ fP.toFinset
  let e : Ideal 𝒪 → ℕ := fun Q => fD.count Q
  have hS_prime : ∀ Q ∈ S, Prime Q := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · exact UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ)
    · exact UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ)
  have hD_prod : D = ∏ Q ∈ S, Q ^ e Q := by
    have h1 : fD.prod = D := hAssoc_eq (UniqueFactorizationMonoid.prod_normalizedFactors hD_ne)
    rw [← h1, Finset.prod_multiset_count]
    refine Finset.prod_subset Finset.subset_union_left fun Q _ hQ => ?_
    have : fD.count Q = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hQ)
    simp [this]
  have hD_iInf : D = ⨅ Q ∈ S, Q ^ e Q := by
    rw [hD_prod]
    refine Ideal.prod_eq_iInf_of_pairwise_isCoprime ?_
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    have hM₁ : Q₁.IsMaximal := (Ideal.isPrime_of_prime (hS_prime Q₁ hQ₁)).isMaximal (hS_prime Q₁ hQ₁).ne_zero
    have hM₂ : Q₂.IsMaximal := (Ideal.isPrime_of_prime (hS_prime Q₂ hQ₂)).isMaximal (hS_prime Q₂ hQ₂).ne_zero
    exact (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hM₁ hM₂ hne)).pow
  have hex_zQ : ∀ Q ∈ S, ∃ zQ ∈ D, zQ ∉ Q ^ (e Q + 1) := by
    intro Q hQ
    by_contra h
    push Not at h
    have hle : D ≤ Q ^ (e Q + 1) := fun x hx => h x hx
    obtain ⟨R, hR⟩ := Ideal.dvd_iff_le.mpr hle
    have hR_ne : R ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mul_bot] at hR
      exact hD_ne hR
    have hpQ : Prime Q := hS_prime Q hQ
    have hnormQ : normalize Q = Q := hAssoc_eq (associated_normalize Q).symm
    have hpow_ne : Q ^ (e Q + 1) ≠ 0 := pow_ne_zero _ hpQ.ne_zero
    have hf_eq : fD = Multiset.replicate (e Q + 1) Q + UniqueFactorizationMonoid.normalizedFactors R := by
      change UniqueFactorizationMonoid.normalizedFactors D = _
      rw [hR, UniqueFactorizationMonoid.normalizedFactors_mul hpow_ne hR_ne,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hpQ.irreducible, hnormQ]
      simp [Multiset.nsmul_singleton]
    have hcnt : e Q + 1 ≤ fD.count Q := by
      rw [hf_eq, Multiset.count_add, Multiset.count_replicate_self]
      exact Nat.le_add_right _ _
    exact Nat.not_succ_le_self (e Q) hcnt
  choose zQ hzQ_mem hzQ_nmem using hex_zQ
  obtain ⟨z, hz_crt⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun Q => Q) (fun Q => e Q + 1) hS_prime (fun _ _ _ _ h => h) (fun Q => zQ Q.1 Q.2)
  have hz_mem_pow : ∀ Q ∈ S, z ∈ Q ^ e Q := by
    intro Q hQ
    have h1 : zQ Q hQ ∈ Q ^ e Q := (le_iInf₂_iff.mp hD_iInf.le) Q hQ (hzQ_mem Q hQ)
    have h2 : z - zQ Q hQ ∈ Q ^ e Q :=
      Ideal.pow_le_pow_right (Nat.le_succ _) (hz_crt Q hQ)
    have heq : z = zQ Q hQ - (-(z - zQ Q hQ)) := by ring
    rw [heq]
    exact sub_mem h1 (neg_mem h2)
  have hz_nmem_succ : ∀ Q ∈ S, z ∉ Q ^ (e Q + 1) := by
    intro Q hQ hz_in
    have h1 : zQ Q hQ = z - (z - zQ Q hQ) := by ring
    exact hzQ_nmem Q hQ (h1 ▸ sub_mem hz_in (hz_crt Q hQ))
  have hz_mem_D : z ∈ D := by
    rw [hD_iInf]
    exact (Submodule.mem_iInf _).mpr fun Q => (Submodule.mem_iInf _).mpr fun hQ => hz_mem_pow Q hQ
  have hS_from_P : ∃ Q₀ ∈ S, Q₀ ∈ fP.toFinset := by
    obtain ⟨M, hM_max, hPM⟩ := Ideal.exists_le_maximal P hP_ne_top
    have hM_prime : Prime M :=
      (Ideal.prime_iff_isPrime (fun hbot => hP_ne (le_bot_iff.mp (hbot ▸ hPM)))).mpr hM_max.isPrime
    have hM_dvd : M ∣ P := Ideal.dvd_iff_le.mpr hPM
    have hM_mem : M ∈ fP :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hP_ne).mpr ⟨hM_prime, hM_dvd⟩
    exact ⟨M, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hM_mem), Multiset.mem_toFinset.mpr hM_mem⟩
  have hz_ne : z ≠ 0 := by
    obtain ⟨Q₀, hQ₀, _⟩ := hS_from_P
    intro h0
    exact hz_nmem_succ Q₀ hQ₀ (h0 ▸ Submodule.zero_mem _)
  have hz_dvd : D ∣ Ideal.span {z} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem_D))
  obtain ⟨J, hJ_eq⟩ := hz_dvd
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mul_bot] at hJ_eq
    have : z ∈ (⊥ : Ideal 𝒪) := hJ_eq ▸ Ideal.subset_span (Set.mem_singleton z)
    exact hz_ne (Ideal.mem_bot.mp this)
  have hJ_cop : J ⊔ P = ⊤ := by
    by_contra hne
    obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal (J ⊔ P) hne
    have hPM : P ≤ M := le_trans le_sup_right hle
    have hJM : J ≤ M := le_trans le_sup_left hle
    have hM_prime : Prime M :=
      (Ideal.prime_iff_isPrime (fun hbot => hP_ne (le_bot_iff.mp (hbot ▸ hPM)))).mpr hM_max.isPrime
    have hM_mem_fP : M ∈ fP :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hP_ne).mpr ⟨hM_prime, Ideal.dvd_iff_le.mpr hPM⟩
    have hM_mem_S : M ∈ S := Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hM_mem_fP)
    have hDM : D ≤ M ^ e M := (le_iInf₂_iff.mp hD_iInf.le) M hM_mem_S
    have hspan_le : Ideal.span {z} ≤ M ^ (e M + 1) := by
      rw [hJ_eq, pow_succ]
      exact Ideal.mul_mono hDM hJM
    exact hz_nmem_succ M hM_mem_S (hspan_le (Ideal.subset_span (Set.mem_singleton z)))
  have h1_sup : (1 : 𝒪) ∈ J ⊔ P := hJ_cop.symm ▸ Submodule.mem_top
  obtain ⟨w, hwJ, t, htP, hwt⟩ := Submodule.mem_sup.mp h1_sup
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp htP
  have hw_eq : w = 1 - (p.val : 𝒪) * u := by
    have : w + (p.val : 𝒪) * u = 1 := hu ▸ hwt
    exact eq_sub_of_add_eq this
  let y : K := (w : K) / (z : K)
  have hy_trace : ∀ x : 𝒪, ‖(Algebra.trace ℚ K ((x : K) * y) : Cp)‖ ≤ 1 := by
    have hD_frac_ne : (D : FractionalIdeal (nonZeroDivisors 𝒪) K) ≠ 0 := by
      simpa using hD_ne
    have hy_inv : y ∈ (D : FractionalIdeal (nonZeroDivisors 𝒪) K)⁻¹ := by
      rw [FractionalIdeal.mem_inv_iff hD_frac_ne]
      intro d hd
      obtain ⟨d₀, hd₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hd
      have hdw : d₀ * w ∈ Ideal.span {z} := by
        rw [hJ_eq]
        exact Ideal.mul_mem_mul hd₀ hwJ
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hdw
      have hyd : y * algebraMap 𝒪 K d₀ = algebraMap 𝒪 K c := by
        change (w : K) / (z : K) * (d₀ : K) = (c : K)
        have hzK_ne : (z : K) ≠ 0 := by
          exact_mod_cast hz_ne
        field_simp [hzK_ne]
        have hcK := congrArg (algebraMap 𝒪 K) hc
        change (c : K) * (z : K) = (d₀ : K) * (w : K) at hcK
        rw [mul_comm (w : K) (d₀ : K), mul_comm (z : K) (c : K)]
        exact hcK.symm
      rw [hyd]
      exact (FractionalIdeal.mem_one_iff (nonZeroDivisors 𝒪)).mpr ⟨c, rfl⟩
    rw [coeIdeal_differentIdeal ℤ ℚ K 𝒪, inv_inv] at hy_inv
    intro x
    have hx_mem : (x : K) ∈ (1 : FractionalIdeal (nonZeroDivisors 𝒪) K) :=
      (FractionalIdeal.mem_one_iff (nonZeroDivisors 𝒪)).mpr ⟨x, rfl⟩
    have htr_mem := (FractionalIdeal.mem_dual one_ne_zero).mp hy_inv (x : K) hx_mem
    obtain ⟨m, hm⟩ := htr_mem
    have htr_eq : Algebra.trace ℚ K ((x : K) * y) = (m : ℚ) := by
      rw [mul_comm]
      exact hm.symm
    rw [htr_eq]
    simpa using hp_int_norm_le m
  have hvy_le : ∀ v : Conjectures.Bsd.SeedPlace.FinEmb K p, ‖v (a • y)‖ ≤ 1 := ha y hy_trace
  have hprod_ay : ‖(Algebra.norm ℚ (a • y) : Cp)‖ ≤ 1 := by
    rw [← Conjectures.Bsd.SeedPlace.prod_embeddings K Cp (a • y), norm_prod]
    have haux : ∀ s : Finset (Conjectures.Bsd.SeedPlace.FinEmb K p),
        ∏ v ∈ s, ‖v (a • y)‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert v₀ s hv₀ ih =>
        rw [Finset.prod_insert hv₀]
        exact (mul_le_mul (hvy_le v₀) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact haux Finset.univ
  have hnorm_ay : ‖(a : Cp)‖ ^ Module.finrank ℚ K * ‖(Algebra.norm ℚ y : Cp)‖ ≤ 1 := by
    have : Algebra.norm ℚ (a • y) = a ^ Module.finrank ℚ K * Algebra.norm ℚ y := by
      rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap]
    rw [this] at hprod_ay
    simpa [map_mul, map_pow, norm_mul, norm_pow] using hprod_ay
  have hnorm_w : ‖(Algebra.norm ℚ (w : K) : Cp)‖ = 1 := by
    rw [← Conjectures.Bsd.SeedPlace.prod_embeddings K Cp (w : K), norm_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    have hvw : v (w : K) = (1 : Cp) + (-((p.val : Cp) * v (u : K))) := by
      rw [hw_eq]
      simp [sub_eq_add_neg]
    have hlt : ‖-((p.val : Cp) * v (u : K))‖ < ‖(1 : Cp)‖ := by
      rw [norm_neg, norm_mul, norm_one]
      calc ‖(p.val : Cp)‖ * ‖v (u : K)‖
          ≤ ‖(p.val : Cp)‖ * 1 := mul_le_mul_of_nonneg_left (hnorm_int_emb u v) (norm_nonneg _)
        _ = ‖(p.val : Cp)‖ := mul_one _
        _ < 1 := hp_lt_one
    rw [hvw, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, norm_one]
  have hnot_dvd_J : ¬ p.val ∣ J.absNorm := by
    intro hdvd
    have : Finite (𝒪 ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ_ne
    have : Fintype (𝒪 ⧸ J) := Fintype.ofFinite _
    have hcard : Fintype.card (𝒪 ⧸ J) = J.absNorm := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_eq_fintype_card]
    obtain ⟨g, hg_ord⟩ := exists_prime_addOrderOf_dvd_card p.val (hcard.symm ▸ hdvd)
    have hpg : (p.val : 𝒪 ⧸ J) * g = 0 := by
      rw [← nsmul_eq_mul, ← hg_ord]
      exact addOrderOf_nsmul_eq_zero g
    have hmk_w : Ideal.Quotient.mk J w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hwJ
    have h1_mk : (Ideal.Quotient.mk J u) * (p.val : 𝒪 ⧸ J) = 1 := by
      have : (1 : 𝒪 ⧸ J) - (p.val : 𝒪 ⧸ J) * Ideal.Quotient.mk J u = 0 := by
        simpa [hw_eq] using hmk_w
      have := sub_eq_zero.mp this
      rw [mul_comm] at this
      exact this.symm
    have hg0 : g = 0 := by
      calc g = 1 * g := (one_mul g).symm
        _ = (Ideal.Quotient.mk J u * (p.val : 𝒪 ⧸ J)) * g := by rw [h1_mk]
        _ = Ideal.Quotient.mk J u * ((p.val : 𝒪 ⧸ J) * g) := mul_assoc _ _ _
        _ = 0 := by rw [hpg, mul_zero]
    rw [hg0, addOrderOf_zero] at hg_ord
    exact p.property.ne_one hg_ord.symm
  have hnorm_int_natAbs : ∀ m : ℤ, ‖(m : Cp)‖ = ‖(m.natAbs : Cp)‖ := fun m => by
    rcases m.natAbs_eq with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp [norm_neg]
  have hnorm_z : ‖(Algebra.norm ℚ (z : K) : Cp)‖ = ‖(NumberField.discr K : Cp)‖ := by
    have hz_loc : Algebra.norm ℚ (z : K) = (Algebra.norm ℤ z : ℚ) := by
      exact Algebra.norm_localization ℤ (nonZeroDivisors ℤ) z
    rw [hz_loc]
    simp only [Rat.cast_intCast]
    rw [hnorm_int_natAbs (Algebra.norm ℤ z), hnorm_int_natAbs (NumberField.discr K)]
    have habs : (Algebra.norm ℤ z).natAbs = (NumberField.discr K).natAbs * J.absNorm := by
      rw [← Ideal.absNorm_span_singleton, hJ_eq, map_mul, hD_abs]
    rw [habs, Nat.cast_mul, norm_mul, hp_nat_norm_one J.absNorm hnot_dvd_J, mul_one]
  have hy_mul_z : y * (z : K) = (w : K) := by
    have hzK_ne : (z : K) ≠ 0 := by exact_mod_cast hz_ne
    exact div_mul_cancel₀ (w : K) hzK_ne
  have hny_nd : ‖(Algebra.norm ℚ y : Cp)‖ * ‖(NumberField.discr K : Cp)‖ = 1 := by
    rw [← hnorm_z, ← norm_mul, ← Rat.cast_mul, ← map_mul, hy_mul_z, hnorm_w]
  calc ‖(a : Cp)‖ ^ Module.finrank ℚ K
      = ‖(a : Cp)‖ ^ Module.finrank ℚ K * 1 := (mul_one _).symm
    _ = ‖(a : Cp)‖ ^ Module.finrank ℚ K * (‖(Algebra.norm ℚ y : Cp)‖ * ‖(NumberField.discr K : Cp)‖) := by
        rw [hny_nd]
    _ = (‖(a : Cp)‖ ^ Module.finrank ℚ K * ‖(Algebra.norm ℚ y : Cp)‖) * ‖(NumberField.discr K : Cp)‖ := by
        ring
    _ ≤ 1 * ‖(NumberField.discr K : Cp)‖ :=
        mul_le_mul_of_nonneg_right hnorm_ay (norm_nonneg _)
    _ = ‖(NumberField.discr K : Cp)‖ := one_mul _
