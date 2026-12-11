import Mathlib

open MeasureTheory Set
open scoped BigOperators ENNReal Interval

private theorem minorArcBessel {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Icc (0 : ℝ) 1) {F : ℝ → ℂ} (hF : Continuous F) (E : Finset ℤ) :
    (∑ k ∈ E, ‖∫ α in s, F α *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))‖ ^ 2) ≤
      ∫ α in s, ‖F α‖ ^ 2 := by
  classical
  let f := s.indicator F
  have hrestrict : ((volume : Measure ℝ).restrict (Icc 0 1)).restrict s =
      volume.restrict s := by
    rw [Measure.restrict_restrict hs, inter_eq_left.mpr hsub]
  have hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    change MemLp (s.indicator F) 2 (volume.restrict (Ioc (0 : ℝ) 1))
    rw [memLp_indicator_iff_restrict hs.nullMeasurableSet, restrict_Ioc_eq_restrict_Icc, hrestrict]
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
      hF.norm.continuousOn
    have : IsFiniteMeasure (volume.restrict s) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
    apply MemLp.of_bound hF.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hs] with α hα
    exact hC ⟨α, hsub hα, rfl⟩
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hcoeff (k : ℤ) : fourierCoeffOn h01 f k = ∫ α in s, F α *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)) := by
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le h01.le,
      ← integral_Icc_eq_integral_Ioc]
    have hfun : (fun α : ℝ => fourier (-k) (α : AddCircle ((1 : ℝ) - 0)) • f α) =
        s.indicator (fun α => F α *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))) := by
      funext α
      rw [fourier_coe_apply]
      by_cases hα : α ∈ s
      · simp only [f, indicator_of_mem hα, smul_eq_mul, sub_zero, Complex.ofReal_one, div_one,
          Int.cast_neg]
        ring_nf
      · simp [f, hα]
    rw [hfun, integral_indicator hs, hrestrict, sub_zero, div_one, one_smul]
  have hnorm : (fun α => ‖f α‖ ^ 2) = s.indicator (fun α => ‖F α‖ ^ 2) := by
    funext α
    by_cases hα : α ∈ s <;> simp [f, hα]
  have hParseval := hasSum_sq_fourierCoeffOn h01 hf
  simp only [hcoeff, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le h01.le] at hParseval
  rw [← integral_Icc_eq_integral_Ioc, hnorm, integral_indicator hs, hrestrict] at hParseval
  exact sum_le_hasSum E (fun k _ => sq_nonneg _) hParseval

private theorem dyadicMinorArcEnergy : (letI := Classical.propDecidable;
∀ (X L K : ℕ) (lam M_sup : ℝ) (w : ℕ → ℝ) (m_arcs : Set ℝ) (E : Finset ℤ),
  1 ≤ X → 1 ≤ L → 1 ≤ K → 0 < lam → lam < 1 → 0 ≤ M_sup →
  MeasurableSet m_arcs →
  m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  let S_w : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((w n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let G_L : ℝ → ℂ := fun α =>
    ∑ v ∈ Finset.Icc 1 L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ));
  (∀ α ∈ m_arcs, ‖S_w α‖ ≤ M_sup) →
  let R_2k : ℤ → ℂ := fun k =>
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
      (fun α : ℝ =>
        ((S_w α) ^ 2) * ((G_L α) ^ K) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ)));
  (∑ k ∈ E, ‖R_2k k‖ ^ 2) ≤
    ((lam * (L : ℝ)) ^ (2 * K)) *
      MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
        (fun α : ℝ => ‖S_w α‖ ^ 4) +
    (M_sup ^ 4) * ((L : ℝ) ^ (2 * K)) *
      MeasureTheory.volume.real
        {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ lam * (L : ℝ) ≤ ‖G_L α‖}) := by
  classical
  intro X L K lam M_sup w m_arcs E _ _ _ hlam _ _ hm hsub S_w G_L hSbound R_2k
  have hS : Continuous S_w := continuous_finsetSum _ fun _ _ => by fun_prop
  have hG : Continuous G_L := continuous_finsetSum _ fun _ _ => by fun_prop
  have hGbound (α : ℝ) : ‖G_L α‖ ≤ (L : ℝ) := by
    dsimp only [G_L]
    refine (norm_sum_le _ _).trans ?_
    have hphase (v : ℕ) : ‖Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ) =
        ((2 * Real.pi * ((2 ^ v : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp_rw [hphase]
    simp
  let A : Set ℝ := {α | 0 ≤ α ∧ α ≤ 1 ∧ lam * (L : ℝ) ≤ ‖G_L α‖}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_le measurable_const hG.norm.measurable))
  have hAsub : A ⊆ Icc 0 1 := fun _ h => ⟨h.1, h.2.1⟩
  have hAfin : volume A ≠ ∞ := ((measure_mono hAsub).trans_lt measure_Icc_lt_top).ne
  have : IsFiniteMeasure (volume.restrict m_arcs) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne
  let c : ℝ := (lam * (L : ℝ)) ^ (2 * K)
  let d : ℝ := M_sup ^ 4 * (L : ℝ) ^ (2 * K)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hlow : IntegrableOn (fun α => c * ‖S_w α‖ ^ 4) m_arcs :=
    (((hS.norm.pow 4).const_mul c).continuousOn.integrableOn_compact
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).mono_set hsub
  have hhigh : IntegrableOn (A.indicator (fun _ => d)) m_arcs :=
    Integrable.indicator (integrable_const d) hA
  have hpoint (α : ℝ) (hα : α ∈ m_arcs) :
      ‖S_w α‖ ^ 4 * ‖G_L α‖ ^ (2 * K) ≤
        c * ‖S_w α‖ ^ 4 + A.indicator (fun _ => d) α := by
    by_cases h : lam * (L : ℝ) ≤ ‖G_L α‖
    · rw [indicator_of_mem (show α ∈ A from ⟨(hsub hα).1, (hsub hα).2, h⟩)]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hc (by positivity)))
      exact mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hSbound α hα) _)
        (pow_le_pow_left₀ (norm_nonneg _) (hGbound α) _) (by positivity)
        (pow_nonneg ((norm_nonneg _).trans (hSbound α hα)) _)
    · have hnot : α ∉ A := fun ha => h ha.2.2
      rw [indicator_of_notMem hnot, add_zero, mul_comm c]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge h) _) (by positivity)
  have hF : Continuous (fun α => S_w α ^ 2 * G_L α ^ K) :=
    (hS.pow 2).mul (hG.pow K)
  have hb := minorArcBessel hm hsub hF E
  have hnorm (α : ℝ) :
      ‖S_w α ^ 2 * G_L α ^ K‖ ^ 2 = ‖S_w α‖ ^ 4 * ‖G_L α‖ ^ (2 * K) := by
    rw [norm_mul, mul_pow, norm_pow, norm_pow, ← pow_mul, ← pow_mul, Nat.mul_comm K 2]
  simp_rw [hnorm] at hb
  change _ ≤ c * (∫ α in m_arcs, ‖S_w α‖ ^ 4) + d * volume.real A
  refine hb.trans ((setIntegral_mono_of_nonneg (fun α _ => by positivity) hpoint
    (hlow.add hhigh)).trans ?_)
  rw [integral_add hlow hhigh, integral_const_mul, setIntegral_indicator hA,
    setIntegral_const, smul_eq_mul, mul_comm _ d]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (measureReal_mono inter_subset_right hAfin) hd) _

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

private theorem fullLinnikCoefficientZero (X L K M : ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, w n ≠ 0 → Nat.Prime n)
    (hM : ¬ ∃ (p₁ p₂ : ℕ) (v : Fin K → ℕ),
      Nat.Prime p₁ ∧ p₁ ≤ X ∧ Nat.Prime p₂ ∧ p₂ ≤ X ∧
      (∀ j : Fin K, 1 ≤ v j ∧ v j ≤ L) ∧
      p₁ + p₂ + (∑ j : Fin K, 2 ^ (v j)) = M) :
    (∫ α in Icc (0 : ℝ) 1,
      (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))) ^ 2 *
      (∑ v ∈ Finset.Icc 1 L, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ))) ^ K *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) * (α : ℂ))) = 0 := by
  classical
  let A := Finset.Icc 1 X
  let V := Fintype.piFinset (fun _ : Fin K => Finset.Icc 1 L)
  let total (i j : ℕ) (v : Fin K → ℕ) : ℕ := i + j + ∑ t, 2 ^ v t
  let term (i j : ℕ) (v : Fin K → ℕ) (α : ℝ) : ℂ :=
    (w i : ℂ) * (w j : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((total i j v : ℤ) - (M : ℤ) : ℤ) : ℂ) * (α : ℂ))
  have hterm (i j : ℕ) (v : Fin K → ℕ) : Continuous (term i j v) := by
    dsimp only [term]
    fun_prop
  calc
    _ = ∫ α in Icc (0 : ℝ) 1, ∑ i ∈ A, ∑ j ∈ A, ∑ v ∈ V, term i j v α := by
      apply congrArg (fun f : ℝ → ℂ => ∫ α in Icc (0 : ℝ) 1, f α)
      funext α
      let f (n : ℕ) := (w n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ))
      have hf : (∑ n ∈ A, f n) ^ 2 = ∑ i ∈ A, ∑ j ∈ A, f i * f j := by
        rw [pow_two, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      change (∑ n ∈ A, f n) ^ 2 * _ * _ = _
      rw [hf, Finset.sum_pow' _ _ K]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [f]
      rw [← Complex.exp_sum]
      have hsum :
          (∑ t : Fin K, 2 * (Real.pi : ℂ) * Complex.I *
            (((2 ^ v t : ℕ) : ℝ) : ℂ) * (α : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (↑(∑ t : Fin K, (2 ^ v t : ℕ)) : ℂ) *
            (α : ℂ) := by
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum]
      dsimp only [term, total]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * Complex.I *
          ((i : ℂ) + (j : ℂ) + (∑ t : Fin K, (2 : ℂ) ^ v t) - (M : ℂ)) * (α : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (α : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (α : ℂ)) +
          2 * (Real.pi : ℂ) * Complex.I * (∑ t : Fin K, (2 : ℂ) ^ v t) * (α : ℂ) +
          -2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) * (α : ℂ) by ring]
      simp only [Complex.exp_add]
      ring
    _ = ∑ i ∈ A, ∑ j ∈ A, ∑ v ∈ V, ∫ α in Icc (0 : ℝ) 1, term i j v α := by
      rw [integral_finsetSum A (fun i _ =>
        (continuous_finsetSum A fun j _ =>
          continuous_finsetSum V fun v _ => hterm i j v).integrableOn_Icc)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum A (fun j _ =>
        (continuous_finsetSum V fun v _ => hterm i j v).integrableOn_Icc)]
      exact Finset.sum_congr rfl fun j _ =>
        integral_finsetSum V fun v _ => (hterm i j v).integrableOn_Icc
    _ = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
        Finset.sum_eq_zero fun v hv => ?_
      by_cases heq : total i j v = M
      · by_cases hwi : w i = 0
        · simp [term, hwi]
        by_cases hwj : w j = 0
        · simp [term, hwj]
        exact (hM ⟨i, j, v, hw i hwi, (Finset.mem_Icc.mp hi).2,
          hw j hwj, (Finset.mem_Icc.mp hj).2,
          fun t => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv t), heq⟩).elim
      · have hfreq : (total i j v : ℤ) - (M : ℤ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast heq)
        simp only [term]
        rw [integral_const_mul, integralIntegerFrequency _ hfreq, mul_zero]

theorem Conjectures.Goldbach.ExploreLinnik2kExponentialDecayExceptionalBound : (letI := Classical.propDecidable;
∀ (X L K : ℕ) (lam M_sup Δ : ℝ) (w : ℕ → ℝ) (m_arcs : Set ℝ) (E E_maj : Finset ℕ),
  1 ≤ X → 1 ≤ L → 1 ≤ K → 0 < lam → lam < 1 → 0 ≤ M_sup → 0 < Δ →
  (∀ n : ℕ, w n ≠ 0 → Nat.Prime n) →
  MeasurableSet m_arcs → m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  (∀ M ∈ E, ¬ ∃ (p₁ p₂ : ℕ) (v : Fin K → ℕ),
    Nat.Prime p₁ ∧ p₁ ≤ X ∧ Nat.Prime p₂ ∧ p₂ ≤ X ∧
    (∀ j : Fin K, 1 ≤ v j ∧ v j ≤ L) ∧
    p₁ + p₂ + (∑ j : Fin K, 2 ^ (v j)) = M) →
  let S_w : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((w n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let G_L : ℝ → ℂ := fun α =>
    ∑ v ∈ Finset.Icc 1 L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ));
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs;
  (∀ α ∈ m_arcs, ‖S_w α‖ ≤ M_sup) →
  (∀ M ∈ E, M ∉ E_maj →
    Δ ≤ ‖MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
      (fun α : ℝ => ((S_w α) ^ 2) * ((G_L α) ^ K) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) * (α : ℂ)))‖) →
  (E.card : ℝ) ≤
    (E_maj.card : ℝ) +
      (1 / (Δ ^ 2)) *
        (((lam * (L : ℝ)) ^ (2 * K)) *
          MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
            (fun α : ℝ => ‖S_w α‖ ^ 4) +
        (M_sup ^ 4) * ((L : ℝ) ^ (2 * K)) *
          MeasureTheory.volume.real
            {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ lam * (L : ℝ) ≤ ‖G_L α‖})) := by
  classical
  intro X L K lam M_sup Δ w m_arcs E E_maj hX hL hK hlam hlam1 hMsup hΔ
    hw hm hsub hE S_w G_L maj_arcs hSbound hmaj
  have hS : Continuous S_w := by
    dsimp only [S_w]
    exact continuous_finsetSum _ fun n _ => by fun_prop
  have hG : Continuous G_L := by
    dsimp only [G_L]
    exact continuous_finsetSum _ fun v _ => by fun_prop
  let R_min (k : ℕ) : ℂ := ∫ α in m_arcs, S_w α ^ 2 * G_L α ^ K *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
  have hΔmin (k : ℕ) (hk : k ∈ E \ E_maj) : Δ ≤ ‖R_min k‖ := by
    obtain ⟨hkE, hkmaj⟩ := Finset.mem_sdiff.mp hk
    let g (α : ℝ) : ℂ := S_w α ^ 2 * G_L α ^ K *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ))
    have hg : Continuous g := by
      dsimp only [g]
      fun_prop
    have hzero : (∫ α in Icc (0 : ℝ) 1, g α) = 0 :=
      fullLinnikCoefficientZero X L K k w hw (hE k hkE)
    have heq : (∫ α in maj_arcs, g α) = -R_min k := by
      change (∫ α in Icc (0 : ℝ) 1 \ m_arcs, g α) = -R_min k
      rw [setIntegral_sdiff hm hg.integrableOn_Icc hsub, hzero, zero_sub]
    have h := hmaj k hkE hkmaj
    change Δ ≤ ‖∫ α in maj_arcs, g α‖ at h
    rwa [heq, norm_neg] at h
  let A := E \ E_maj
  let castInt : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), fun _ _ h => Int.ofNat.inj h⟩
  have hcast (n : ℕ) : (castInt n : ℂ) = (n : ℂ) := Int.cast_natCast n
  have hEnergy := dyadicMinorArcEnergy
    X L K lam M_sup w m_arcs (A.map castInt) hX hL hK hlam hlam1 hMsup hm hsub hSbound
  dsimp only at hEnergy
  rw [Finset.sum_map] at hEnergy
  have hbound : (A.card : ℝ) * Δ ^ 2 ≤
      (lam * (L : ℝ)) ^ (2 * K) * (∫ α in m_arcs, ‖S_w α‖ ^ 4) +
        M_sup ^ 4 * (L : ℝ) ^ (2 * K) *
          volume.real {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ lam * (L : ℝ) ≤ ‖G_L α‖} := by
    calc
      _ = ∑ _k ∈ A, Δ ^ 2 := by simp
      _ ≤ ∑ k ∈ A, ‖R_min k‖ ^ 2 := by
        exact Finset.sum_le_sum fun k hk => pow_le_pow_left₀ hΔ.le (hΔmin k hk) 2
      _ ≤ _ := by
        simpa only [R_min, hcast] using hEnergy
  have hcount : (E.card : ℝ) ≤ (A.card : ℝ) + (E_maj.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := E) (t := E_maj))
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hΔ)).2 hbound
  rw [one_div_mul_eq_div]
  linarith
