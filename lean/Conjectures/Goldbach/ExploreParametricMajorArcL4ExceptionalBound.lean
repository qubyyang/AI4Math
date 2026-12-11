import Mathlib

open MeasureTheory Set
open scoped BigOperators Interval

private theorem minorArcBessel (S_w : ℝ → ℂ) (hS : Continuous S_w)
    (m_arcs : Set ℝ) (hm : MeasurableSet m_arcs) (hsub : m_arcs ⊆ Icc 0 1)
    (E : Finset ℤ) :
    ∑ k ∈ E, ‖∫ α in m_arcs, S_w α ^ 2 *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))‖ ^ 2 ≤
      ∫ α in m_arcs, ‖S_w α‖ ^ 4 := by
  classical
  let R_min (k : ℤ) : ℂ := ∫ α in m_arcs, S_w α ^ 2 *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
  let f : ℝ → ℂ := m_arcs.indicator (fun α => S_w α ^ 2)
  have hrestrict : ((volume : Measure ℝ).restrict (Icc 0 1)).restrict m_arcs =
      volume.restrict m_arcs := by
    rw [Measure.restrict_restrict hm, inter_eq_left.mpr hsub]
  have hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [show f = m_arcs.indicator (fun α => S_w α ^ 2) from rfl,
      memLp_indicator_iff_restrict hm.nullMeasurableSet, restrict_Ioc_eq_restrict_Icc, hrestrict]
    have h : Continuous (fun α => S_w α ^ 2) := hS.pow 2
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
      h.norm.continuousOn
    have : IsFiniteMeasure (volume.restrict m_arcs) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
    apply MemLp.of_bound h.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hm] with α hα
    exact hC ⟨α, hsub hα, rfl⟩
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hcoeff (k : ℤ) : fourierCoeffOn h01 f k = R_min k := by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le h01.le,
      ← integral_Icc_eq_integral_Ioc]
    have hfun : (fun α : ℝ => fourier (-k) (α : AddCircle ((1 : ℝ) - 0)) • f α) =
        m_arcs.indicator (fun α => S_w α ^ 2 *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by
      funext α
      rw [fourier_coe_apply]
      by_cases hα : α ∈ m_arcs
      · simp only [f, indicator_of_mem hα, smul_eq_mul, sub_zero, Complex.ofReal_one, div_one,
          Int.cast_neg]
        ring_nf
      · simp [f, hα]
    rw [hfun, integral_indicator hm, hrestrict, sub_zero, div_one, one_smul]
  have hnorm : (fun α => ‖f α‖ ^ 2) = m_arcs.indicator (fun α => ‖S_w α‖ ^ 4) := by
    funext α
    by_cases hα : α ∈ m_arcs
    · simp [f, hα, norm_pow, ← pow_mul]
    · simp [f, hα]
  have hParseval := hasSum_sq_fourierCoeffOn h01 hf
  simp only [hcoeff, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le h01.le] at hParseval
  rw [← integral_Icc_eq_integral_Ioc, hnorm, integral_indicator hm, hrestrict] at hParseval
  exact sum_le_hasSum E (fun k _ => sq_nonneg ‖R_min k‖) hParseval

private theorem integralIntegerFrequency (m : ℤ) (hm : m ≠ 0) :
    (∫ α in Icc (0 : ℝ) 1, Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) = 0 := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (by exact_mod_cast hm)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private theorem fullCoefficientZero (A : Finset ℕ) (w : ℕ → ℝ) (k : ℕ)
    (hw : ∀ n, w n ≠ 0 → Nat.Prime n)
    (hk : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) :
    (∫ α in Icc (0 : ℝ) 1,
      (∑ n ∈ A, (w n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) ^ 2 *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) = 0 := by
  let term (i j : ℕ) (α : ℝ) : ℂ := (w i : ℂ) * (w j : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((i : ℤ) + (j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (α : ℂ))
  have hterm (i j : ℕ) : Continuous (term i j) := by
    dsimp only [term]
    fun_prop
  calc
    _ = ∫ α in Icc (0 : ℝ) 1, ∑ i ∈ A, ∑ j ∈ A, term i j α := by
      apply congrArg (fun f : ℝ → ℂ => ∫ α in Icc (0 : ℝ) 1, f α)
      funext α
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, term, Int.cast_sub,
        Int.cast_add, Int.cast_natCast]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((i : ℂ) + (j : ℂ) - (k : ℂ)) * (α : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (α : ℂ) +
         2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (α : ℂ)) +
         -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ) by ring]
      simp only [Complex.exp_add]
      ring
    _ = ∑ i ∈ A, ∑ j ∈ A, ∫ α in Icc (0 : ℝ) 1, term i j α := by
      rw [integral_finsetSum A (fun i _ =>
        (continuous_finsetSum A fun j _ => hterm i j).integrableOn_Icc)]
      exact Finset.sum_congr rfl fun i _ =>
        integral_finsetSum A fun j _ => (hterm i j).integrableOn_Icc
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hij : i + j = k
      · by_cases hi : w i = 0
        · simp [term, hi]
        by_cases hj : w j = 0
        · simp [term, hj]
        exact (hk ⟨i, j, hw i hi, hw j hj, hij⟩).elim
      · have hfreq : (i : ℤ) + (j : ℤ) - (k : ℤ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hij)
        simp only [term]
        rw [integral_const_mul,
          integralIntegerFrequency _ hfreq, mul_zero]


theorem Conjectures.Goldbach.ExploreParametricMajorArcL4ExceptionalBound : (letI := Classical.propDecidable;
∀ (X : ℕ) (w : ℕ → ℝ) (m_arcs : Set ℝ) (E E_maj : Finset ℕ) (Δ : ℝ),
  1 ≤ X → 0 < Δ →
  (∀ n : ℕ, w n ≠ 0 → Nat.Prime n) →
  MeasurableSet m_arcs →
  m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  (∀ k ∈ E, ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = k) →
  let S_w : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((w n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs;
  (∀ k ∈ E, k ∉ E_maj →
    Δ ≤ ‖MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
          (fun α : ℝ =>
            ((S_w α) ^ 2) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖) →
  (E.card : ℝ) ≤
    (E_maj.card : ℝ) +
      (1 / (Δ ^ 2)) *
        MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
          (fun α : ℝ => ‖S_w α‖ ^ 4)) := by
  classical
  intro X w m_arcs E E_maj Δ _ hΔ hw hm hsub hE S_w maj_arcs hmaj
  have hS : Continuous S_w := by
    dsimp only [S_w]
    exact continuous_finsetSum _ fun n _ => by fun_prop
  let R_min (k : ℕ) : ℂ := ∫ α in m_arcs, S_w α ^ 2 *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
  have hΔmin (k : ℕ) (hk : k ∈ E \ E_maj) : Δ ≤ ‖R_min k‖ := by
    obtain ⟨hkE, hkmaj⟩ := Finset.mem_sdiff.mp hk
    let g (α : ℝ) : ℂ := S_w α ^ 2 *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
    have hg : Continuous g := by
      dsimp only [g]
      fun_prop
    have hzero : (∫ α in Icc (0 : ℝ) 1, g α) = 0 :=
      fullCoefficientZero _ w k hw (hE k hkE)
    have heq : (∫ α in maj_arcs, g α) = -R_min k := by
      change (∫ α in Icc (0 : ℝ) 1 \ m_arcs, g α) = -R_min k
      rw [setIntegral_sdiff hm hg.integrableOn_Icc hsub, hzero, zero_sub]
    have h := hmaj k hkE hkmaj
    change Δ ≤ ‖∫ α in maj_arcs, g α‖ at h
    rwa [heq, norm_neg] at h
  let A := E \ E_maj
  let castInt : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), fun _ _ h => Int.ofNat.inj h⟩
  have hcast (n : ℕ) : (castInt n : ℂ) = (n : ℂ) := Int.cast_natCast n
  have hBessel := minorArcBessel S_w hS m_arcs hm hsub (A.map castInt)
  rw [Finset.sum_map] at hBessel
  have hbound : (A.card : ℝ) * Δ ^ 2 ≤ ∫ α in m_arcs, ‖S_w α‖ ^ 4 := by
    calc
      _ = ∑ _k ∈ A, Δ ^ 2 := by simp
      _ ≤ ∑ k ∈ A, ‖R_min k‖ ^ 2 := by
        exact Finset.sum_le_sum fun k hk => pow_le_pow_left₀ hΔ.le (hΔmin k hk) 2
      _ ≤ _ := by
        simpa only [R_min, hcast] using hBessel
  have hcount : (E.card : ℝ) ≤ (A.card : ℝ) + (E_maj.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := E) (t := E_maj))
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hΔ)).2 hbound
  rw [one_div_mul_eq_div]
  linarith
