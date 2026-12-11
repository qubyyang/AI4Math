import Mathlib

open MeasureTheory Set
open scoped BigOperators Interval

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

private theorem fullCoefficient (N k : ℕ) (w : ℕ → ℝ) (hk : k ≤ N) :
    (∫ α in Icc (0 : ℝ) 1,
      (∑ n ∈ Finset.Icc 1 N, (w n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) ^ 2 *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) =
      ∑ i ∈ Finset.Icc 1 (k - 1), (w i : ℂ) * (w (k - i) : ℂ) := by
  let A := Finset.Icc 1 N
  change (∫ α in Icc (0 : ℝ) 1,
    (∑ n ∈ A, (w n : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) ^ 2 *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) = _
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
    _ = ∑ i ∈ Finset.Icc 1 (k - 1), ∑ j ∈ A,
        ∫ α in Icc (0 : ℝ) 1, term i j α := by
      have hsubset : Finset.Icc 1 (k - 1) ⊆ A := by
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
        exact Finset.mem_Icc.mpr ⟨hi₁, by omega⟩
      symm
      refine Finset.sum_subset hsubset fun i hi hout => ?_
      apply Finset.sum_eq_zero
      intro j hj
      obtain ⟨hi₁, _⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hj₁, _⟩ := Finset.mem_Icc.mp hj
      have hfreq : (i : ℤ) + (j : ℤ) - (k : ℤ) ≠ 0 := by
        intro h
        exact hout (Finset.mem_Icc.mpr ⟨hi₁, by omega⟩)
      simp only [term]
      rw [integral_const_mul, integralIntegerFrequency _ hfreq, mul_zero]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
      have hmem : k - i ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single_of_mem (k - i) hmem]
      · have hfreq : (i : ℤ) + ((k - i : ℕ) : ℤ) - (k : ℤ) = 0 := by omega
        dsimp only [term]
        rw [hfreq]
        simp [integral_const]
      · intro j _ hj
        have hfreq : (i : ℤ) + (j : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp only [term]
        rw [integral_const_mul, integralIntegerFrequency _ hfreq, mul_zero]

theorem Conjectures.Goldbach.SynthShortIntervalPerelliPintzMinorArcExceptionalReduction : (letI := Classical.propDecidable;
∀ (X H : ℕ) (c₀ C_m A : ℝ) (minor_arcs : Set ℝ) (E_maj : Finset ℕ),
  16 ≤ X → 1 ≤ H → 0 < c₀ → 0 ≤ C_m → 0 < A →
  MeasurableSet minor_arcs → minor_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  let major_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ minor_arcs;
  let S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 (X + H),
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let evens : Finset ℕ := (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k);
  (∑ k ∈ evens,
    ‖MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
      (fun α : ℝ => ((S α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))‖ ^ 2) ≤
    C_m * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A)) →
  (∀ k ∈ evens, k ∉ E_maj →
    c₀ * (X : ℝ) ≤
      (MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume major_arcs)
        (fun α : ℝ => ((S α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)))).re) →
  ((evens.filter (fun k : ℕ =>
    (∑ n ∈ Finset.Icc 1 (k - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)) = 0)).card : ℝ) ≤
    (E_maj.card : ℝ) + (C_m / (c₀ ^ 2)) * (H : ℝ) * ((Real.log (X : ℝ)) ^ (-A))) := by
  classical
  intro X H c₀ C_m A minor_arcs E_maj hX _ hc₀ _ _ hm hsub major_arcs S evens hminor hmajor
  let E₀ := evens.filter (fun k : ℕ =>
    (∑ n ∈ Finset.Icc 1 (k - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k - n)) = 0)
  let g (k : ℕ) (α : ℝ) : ℂ := (S α) ^ 2 *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
  let R (k : ℕ) : ℂ := ∫ α in minor_arcs, g k α
  have hS : Continuous S := by
    dsimp only [S]
    exact continuous_finsetSum _ fun n _ => by fun_prop
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hevens : evens ⊆ Finset.Ioc X (X + H) :=
    @Finset.filter_subset ℕ (fun k => 2 ∣ k) (fun _ => Classical.propDecidable _) _
  have hpoint (k : ℕ) (hk : k ∈ E₀ \ E_maj) : c₀ * (X : ℝ) ≤ ‖R k‖ := by
    obtain ⟨hk₀, hkmaj⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hke, hsum⟩ := Finset.mem_filter.mp hk₀
    have hkle : k ≤ X + H := (Finset.mem_Ioc.mp (hevens hke)).2
    have hg : Continuous (g k) := by
      dsimp only [g]
      fun_prop
    have hzero : (∫ α in Icc (0 : ℝ) 1, g k α) = 0 := by
      rw [show (∫ α in Icc (0 : ℝ) 1, g k α) = _ from
        fullCoefficient (X + H) k ArithmeticFunction.vonMangoldt hkle]
      exact_mod_cast hsum
    have heq : (∫ α in major_arcs, g k α) = -R k := by
      change (∫ α in Icc (0 : ℝ) 1 \ minor_arcs, g k α) = -R k
      rw [setIntegral_sdiff hm hg.integrableOn_Icc hsub, hzero, zero_sub]
    have h := hmajor k hke hkmaj
    change c₀ * (X : ℝ) ≤ (∫ α in major_arcs, g k α).re at h
    calc
      _ ≤ (∫ α in major_arcs, g k α).re := h
      _ ≤ ‖∫ α in major_arcs, g k α‖ := Complex.re_le_norm _
      _ = ‖R k‖ := by rw [heq, norm_neg]
  have hbound : ((E₀ \ E_maj).card : ℝ) * (c₀ * (X : ℝ)) ^ 2 ≤
      C_m * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A) := calc
    _ = ∑ _k ∈ E₀ \ E_maj, (c₀ * (X : ℝ)) ^ 2 := by simp
    _ ≤ ∑ k ∈ E₀ \ E_maj, ‖R k‖ ^ 2 :=
      Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (mul_pos hc₀ hXpos).le (hpoint k hk) 2
    _ ≤ ∑ k ∈ evens, ‖R k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) fun k _ _ => sq_nonneg ‖R k‖
    _ ≤ _ := hminor
  have hcount : (E₀.card : ℝ) ≤ ((E₀ \ E_maj).card : ℝ) + (E_maj.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := E₀) (t := E_maj))
  have hdiv := (le_div_iff₀ (sq_pos_of_pos (mul_pos hc₀ hXpos))).2 hbound
  have hrhs :
      C_m * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A) /
          (c₀ * (X : ℝ)) ^ 2 =
        (C_m / c₀ ^ 2) * (H : ℝ) * (Real.log (X : ℝ)) ^ (-A) := by
    field_simp [hc₀.ne', hXpos.ne']
  rw [hrhs] at hdiv
  change (E₀.card : ℝ) ≤ _
  linarith
