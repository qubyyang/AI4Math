import Mathlib

private theorem qrhMinorArcBessel (S_w : ℝ → ℂ) (hS : Continuous S_w)
    (m_arcs : Set ℝ) (hm : MeasurableSet m_arcs) (hsub : m_arcs ⊆ Set.Icc 0 1)
    (E : Finset ℤ) :
    ∑ k ∈ E, ‖∫ α in m_arcs, S_w α ^ 2 *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))‖ ^ 2 ≤
      ∫ α in m_arcs, ‖S_w α‖ ^ 4 := by
  classical
  let R_min (k : ℤ) : ℂ := ∫ α in m_arcs, S_w α ^ 2 *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
  let f : ℝ → ℂ := m_arcs.indicator (fun α => S_w α ^ 2)
  have hrestrict : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 1)).restrict m_arcs =
      MeasureTheory.volume.restrict m_arcs := by
    rw [MeasureTheory.Measure.restrict_restrict hm, Set.inter_eq_left.mpr hsub]
  have hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [show f = m_arcs.indicator (fun α => S_w α ^ 2) from rfl,
      MeasureTheory.memLp_indicator_iff_restrict hm.nullMeasurableSet,
      MeasureTheory.restrict_Ioc_eq_restrict_Icc, hrestrict]
    have h : Continuous (fun α => S_w α ^ 2) := hS.pow 2
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).bddAbove_image
      h.norm.continuousOn
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict m_arcs) :=
      MeasureTheory.isFiniteMeasure_restrict.mpr
        ((MeasureTheory.measure_mono hsub).trans_lt measure_Icc_lt_top).ne
    apply MeasureTheory.MemLp.of_bound h.aestronglyMeasurable C
    filter_upwards [MeasureTheory.ae_restrict_mem hm] with α hα
    exact hC ⟨α, hsub hα, rfl⟩
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hcoeff (k : ℤ) : fourierCoeffOn h01 f k = R_min k := by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le h01.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hfun : (fun α : ℝ => fourier (-k) (α : AddCircle ((1 : ℝ) - 0)) • f α) =
        m_arcs.indicator (fun α => S_w α ^ 2 *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by
      funext α
      rw [fourier_coe_apply]
      by_cases hα : α ∈ m_arcs
      · simp only [f, Set.indicator_of_mem hα, smul_eq_mul, sub_zero, Complex.ofReal_one, div_one,
          Int.cast_neg]
        ring_nf
      · simp [f, hα]
    rw [hfun, MeasureTheory.integral_indicator hm, hrestrict, sub_zero, div_one, one_smul]
  have hnorm : (fun α => ‖f α‖ ^ 2) = m_arcs.indicator (fun α => ‖S_w α‖ ^ 4) := by
    funext α
    by_cases hα : α ∈ m_arcs
    · simp [f, hα, norm_pow, ← pow_mul]
    · simp [f, hα]
  have hParseval := hasSum_sq_fourierCoeffOn h01 hf
  simp only [hcoeff, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le h01.le] at hParseval
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioc, hnorm,
    MeasureTheory.integral_indicator hm, hrestrict] at hParseval
  exact sum_le_hasSum E (fun k _ => sq_nonneg ‖R_min k‖) hParseval

private theorem qrhIntegralIntegerFrequency (m : ℤ) (hm : m ≠ 0) :
    (∫ α in Set.Icc (0 : ℝ) 1, Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) = 0 := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (by exact_mod_cast hm)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private theorem qrhFullCoeffEq (X k : ℕ) (hkX : k ≤ X)
    (hno : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) :
    (∫ α in Set.Icc (0 : ℝ) 1,
      (∑ n ∈ Finset.Icc 1 X,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) ^ 2 *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) =
      ((∑ m ∈ Finset.Icc 1 k,
        @ite ℝ (¬ (Nat.Prime m ∧ Nat.Prime (k - m))) (Classical.propDecidable _)
          (ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)) 0 : ℝ) : ℂ) := by
  let S_idx := Finset.Icc 1 X
  let term (i j : ℕ) (α : ℝ) : ℂ :=
    ((ArithmeticFunction.vonMangoldt i : ℝ) : ℂ) *
      ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((i : ℤ) + (j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ))
  have hterm (i j : ℕ) : Continuous (term i j) := by
    dsimp only [term]
    fun_prop
  have hIcc1 : (∫ _α in Set.Icc (0 : ℝ) 1, (1 : ℂ)) = 1 := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  have hexp :
      (∫ α in Set.Icc (0 : ℝ) 1,
        (∑ n ∈ S_idx,
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) ^ 2 *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) =
      ∑ i ∈ S_idx, ∑ j ∈ S_idx, ∫ α in Set.Icc (0 : ℝ) 1, term i j α := by
    calc
      _ = ∫ α in Set.Icc (0 : ℝ) 1, ∑ i ∈ S_idx, ∑ j ∈ S_idx, term i j α := by
        apply congrArg (fun f : ℝ → ℂ => ∫ α in Set.Icc (0 : ℝ) 1, f α)
        funext α
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum, term, S_idx, Int.cast_sub,
          Int.cast_add, Int.cast_natCast]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((i : ℂ) + (j : ℂ) - (k : ℂ)) * (α : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (α : ℂ) +
           2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (α : ℂ)) +
           -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ) by ring]
        simp only [Complex.exp_add]
        ring
      _ = ∑ i ∈ S_idx, ∑ j ∈ S_idx, ∫ α in Set.Icc (0 : ℝ) 1, term i j α := by
        rw [MeasureTheory.integral_finsetSum S_idx (fun i _ =>
          (continuous_finsetSum S_idx fun j _ => hterm i j).integrableOn_Icc)]
        exact Finset.sum_congr rfl fun i _ =>
          MeasureTheory.integral_finsetSum S_idx fun j _ => (hterm i j).integrableOn_Icc
  rw [hexp]
  have hinner (i : ℕ) (hi : i ∈ S_idx) :
      (∑ j ∈ S_idx, ∫ α in Set.Icc (0 : ℝ) 1, term i j α) =
        if i < k then
          (((ArithmeticFunction.vonMangoldt i * ArithmeticFunction.vonMangoldt (k - i) : ℝ) : ℂ))
        else 0 := by
    by_cases hik : i < k
    · rw [ite_eq_left hik]
      have hkm : k - i ∈ S_idx := by
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.le_sub_of_add_le (by linarith)
        · exact (Nat.sub_le k i).trans hkX
      rw [Finset.sum_eq_single (k - i)]
      · have hfreq : (i : ℤ) + ((k - i : ℕ) : ℤ) - (k : ℤ) = 0 := by
          have : i + (k - i) = k := Nat.add_sub_of_le hik.le
          have h' : (i : ℤ) + ((k - i : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast this
          linarith
        have hconst : (fun α : ℝ => term i (k - i) α) =
            fun _ => (((ArithmeticFunction.vonMangoldt i * ArithmeticFunction.vonMangoldt (k - i) : ℝ) : ℂ)) * 1 := by
          funext α
          dsimp only [term]
          rw [hfreq, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_mul]
        rw [hconst, MeasureTheory.integral_const_mul, hIcc1, mul_one]
      · intro j _ hjne
        have hne : i + j ≠ k := by
          intro h
          apply hjne
          exact Nat.eq_sub_of_add_eq' h
        have hfreq : (i : ℤ) + (j : ℤ) - (k : ℤ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hne)
        simp only [term]
        rw [MeasureTheory.integral_const_mul, qrhIntegralIntegerFrequency _ hfreq, mul_zero]
      · intro hnot; exact (hnot hkm).elim
    · rw [ite_eq_right hik]
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hne : i + j ≠ k := by
        have hge : k ≤ i := Nat.le_of_not_lt hik
        exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hge (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1)))
      have hfreq : (i : ℤ) + (j : ℤ) - (k : ℤ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hne)
      simp only [term]
      rw [MeasureTheory.integral_const_mul, qrhIntegralIntegerFrequency _ hfreq, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  rw [Complex.ofReal_sum]
  have hsub : Finset.Icc 1 k ⊆ S_idx := Finset.Icc_subset_Icc_right hkX
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    by_cases hmlt : m < k
    · rw [ite_eq_left hmlt]
      have hnotp : ¬ (Nat.Prime m ∧ Nat.Prime (k - m)) := by
        intro ⟨hp1, hp2⟩
        exact hno ⟨m, k - m, hp1, hp2, Nat.add_sub_of_le hmk⟩
      rw [ite_eq_left hnotp]
    · have hmeq : m = k := Nat.le_antisymm hmk (Nat.le_of_not_lt hmlt)
      rw [ite_eq_right hmlt, hmeq, Nat.sub_self, ArithmeticFunction.map_zero, mul_zero]
      split_ifs <;> simp
  · intro i _ hi_not
    have hge : ¬ (i < k) := by
      intro hlt
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp ‹i ∈ S_idx›).1
      exact hi_not (Finset.mem_Icc.mpr ⟨hi1, hlt.le⟩)
    exact ite_eq_right hge

theorem Conjectures.Goldbach.SynthQuasiRh3over4FullBinaryExceptionalSqrt : (letI := Classical.propDecidable;
∀ (X : ℕ) (c₀ C_m C_pp B : ℝ) (m_arcs : Set ℝ) (E_maj : Finset ℕ),
  16 ≤ X → 0 < c₀ → 0 ≤ C_m → 0 ≤ C_pp → 0 ≤ B →
  MeasurableSet m_arcs → m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs;
  let evens : Finset ℕ := (Finset.Ioc (X / 2) X).filter (fun k : ℕ => 2 ∣ k);
  let S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let R_pp : ℕ → ℝ := fun k =>
    ∑ m ∈ Finset.Icc 1 k,
      if ¬ (Nat.Prime m ∧ Nat.Prime (k - m)) then
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)
      else 0;
  (∀ k ∈ evens, k ∉ E_maj →
    ((3 : ℝ) / 4) * c₀ * (X : ℝ) ≤
      ‖MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
        (fun α : ℝ => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖) →
  MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
    (fun α : ℝ => ‖S α‖ ^ 4) ≤
      C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) →
  (∑ k ∈ evens, R_pp k) ≤ C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2)) →
  ((evens.filter (fun k : ℕ =>
    ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)).card : ℝ) ≤
    (E_maj.card : ℝ) +
      (4 * C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2)) +
      (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)) := by
  intro X c₀ C_m C_pp B m_arcs E_maj hX hc₀ _ _ _ hm hsub maj_arcs evens S R_pp hmaj hmin4 hpp
  have hS : Continuous S := by
    dsimp only [S]
    exact continuous_finsetSum _ fun n _ => by fun_prop
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : 0 < 16) hX)
  let E₀ : Finset ℕ :=
    @Finset.filter ℕ (fun k : ℕ => ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k)
      (fun _ => Classical.propDecidable _) evens
  let R_min (k : ℕ) : ℂ :=
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))
  have hRpp_nn (k : ℕ) : 0 ≤ R_pp k := by
    dsimp only [R_pp]
    refine Finset.sum_nonneg fun m _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  let D : Finset ℕ := E₀ \ E_maj
  let E_pp : Finset ℕ :=
    @Finset.filter ℕ (fun k : ℕ => ((1 : ℝ) / 4) * c₀ * (X : ℝ) ≤ R_pp k)
      (fun _ => Classical.propDecidable _) D
  let E_min : Finset ℕ :=
    @Finset.filter ℕ (fun k : ℕ => ((1 : ℝ) / 2) * c₀ * (X : ℝ) ≤ ‖R_min k‖)
      (fun _ => Classical.propDecidable _) D
  have hDsub : D ⊆ E_pp ∪ E_min := by
    intro k hk
    obtain ⟨hkE₀, hkmaj⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hkev, hkno⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hkE₀
    have hkX : k ≤ X :=
      (Finset.mem_Ioc.mp ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hkev).1).2
    let g (α : ℝ) : ℂ := ((S α) ^ 2) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
    have hg : Continuous g := by dsimp only [g]; fun_prop
    have hfull : (∫ α in Set.Icc (0 : ℝ) 1, g α) = (R_pp k : ℂ) :=
      qrhFullCoeffEq X k hkX hkno
    have hsdiff : (∫ α in maj_arcs, g α) = (R_pp k : ℂ) - R_min k := by
      change (∫ α in Set.Icc (0 : ℝ) 1 \ m_arcs, g α) = (R_pp k : ℂ) - R_min k
      rw [MeasureTheory.setIntegral_sdiff hm hg.integrableOn_Icc hsub, hfull]
    have hmaj_k : ((3 : ℝ) / 4) * c₀ * (X : ℝ) ≤ ‖(R_pp k : ℂ) - R_min k‖ := by
      have h := hmaj k hkev hkmaj
      change ((3 : ℝ) / 4) * c₀ * (X : ℝ) ≤ ‖∫ α in maj_arcs, g α‖ at h
      rwa [hsdiff] at h
    have htri : ‖(R_pp k : ℂ) - R_min k‖ ≤ R_pp k + ‖R_min k‖ := by
      calc
        ‖(R_pp k : ℂ) - R_min k‖ ≤ ‖(R_pp k : ℂ)‖ + ‖R_min k‖ := norm_sub_le _ _
        _ = R_pp k + ‖R_min k‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hRpp_nn k)]
    rw [Finset.mem_union]
    by_cases hcase : ((1 : ℝ) / 4) * c₀ * (X : ℝ) ≤ R_pp k
    · exact Or.inl ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hk, hcase⟩)
    · right
      have hmin_k : ((1 : ℝ) / 2) * c₀ * (X : ℝ) ≤ ‖R_min k‖ := by linarith
      exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hk, hmin_k⟩
  have hEpp_sub : E_pp ⊆ evens := fun k hk =>
    ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp
      (Finset.mem_sdiff.mp
        ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hk).1).1).1
  have hEpp_card : (E_pp.card : ℝ) ≤ (4 * C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2)) := by
    have hpos : 0 < ((1 : ℝ) / 4) * c₀ * (X : ℝ) := by positivity
    have hsum : (E_pp.card : ℝ) * (((1 : ℝ) / 4) * c₀ * (X : ℝ)) ≤ C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2)) := by
      calc
        (E_pp.card : ℝ) * (((1 : ℝ) / 4) * c₀ * (X : ℝ))
          = ∑ _k ∈ E_pp, ((1 : ℝ) / 4) * c₀ * (X : ℝ) := by simp
        _ ≤ ∑ k ∈ E_pp, R_pp k :=
          Finset.sum_le_sum fun k hk =>
            ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hk).2
        _ ≤ ∑ k ∈ evens, R_pp k :=
          Finset.sum_le_sum_of_subset_of_nonneg hEpp_sub fun k _ _ => hRpp_nn k
        _ ≤ C_pp * ((X : ℝ) ^ ((3 : ℝ) / 2)) := hpp
    have hdiv := (le_div_iff₀ hpos).2 hsum
    refine hdiv.trans_eq ?_
    have hrpow : (X : ℝ) ^ ((3 : ℝ) / 2) = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) := by
      rw [show ((3 : ℝ) / 2) = ((1 : ℝ) / 2) + 1 by norm_num, Real.rpow_add hXpos, Real.rpow_one]
    rw [hrpow]
    have hc0 : c₀ ≠ 0 := hc₀.ne'
    have hX0 : (X : ℝ) ≠ 0 := hXpos.ne'
    field_simp [hc0, hX0]
  have hEmin_card : (E_min.card : ℝ) ≤
      (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) := by
    have hpos : 0 < ((1 : ℝ) / 2) * c₀ * (X : ℝ) := by positivity
    let castInt : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), fun _ _ h => Int.ofNat.inj h⟩
    have hcast (n : ℕ) : (castInt n : ℂ) = (n : ℂ) := Int.cast_natCast n
    have hBessel := qrhMinorArcBessel S hS m_arcs hm hsub (E_min.map castInt)
    rw [Finset.sum_map] at hBessel
    have hsum : (E_min.card : ℝ) * (((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2 ≤
        C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) := by
      calc
        (E_min.card : ℝ) * (((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2
          = ∑ _k ∈ E_min, (((1 : ℝ) / 2) * c₀ * (X : ℝ)) ^ 2 := by simp
        _ ≤ ∑ k ∈ E_min, ‖R_min k‖ ^ 2 :=
          Finset.sum_le_sum fun k hk => pow_le_pow_left₀ hpos.le
            (((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hk).2) 2
        _ ≤ ∫ α in m_arcs, ‖S α‖ ^ 4 := by
          simpa only [R_min, hcast] using hBessel
        _ ≤ C_m * ((X : ℝ) ^ ((5 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B) := hmin4
    have hdiv := (le_div_iff₀ (sq_pos_of_pos hpos)).2 hsum
    refine hdiv.trans_eq ?_
    have hrpow : (X : ℝ) ^ ((5 : ℝ) / 2) = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ 2 := by
      rw [show ((5 : ℝ) / 2) = ((1 : ℝ) / 2) + (2 : ℕ) by norm_num, Real.rpow_add hXpos,
        Real.rpow_natCast]
    rw [hrpow]
    have hc0 : c₀ ≠ 0 := hc₀.ne'
    have hX0 : (X : ℝ) ≠ 0 := hXpos.ne'
    field_simp [hc0, hX0]
    ring
  have hD_card : (D.card : ℝ) ≤ (E_pp.card : ℝ) + (E_min.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hDsub).trans (Finset.card_union_le E_pp E_min)
  have hE0_card : (E₀.card : ℝ) ≤ (D.card : ℝ) + (E_maj.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := E₀) (t := E_maj))
  change (E₀.card : ℝ) ≤
    (E_maj.card : ℝ) +
      (4 * C_pp / c₀) * ((X : ℝ) ^ ((1 : ℝ) / 2)) +
      (4 * C_m / (c₀ ^ 2)) * ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)
  linarith

