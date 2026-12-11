import Mathlib

private theorem integralIntegerFrequency (m : ℤ) :
    MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α : ℝ =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) =
    if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
        (by exact_mod_cast hm)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [mul_comm _ (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

private theorem laplaceParseval : (letI := Classical.propDecidable;
∀ (N : ℕ) (σ : ℝ), 2 ≤ N → 0 < σ →
  let G_N : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 N,
      (((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)));
  MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
    (fun α : ℝ =>
      ((G_N α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))) =
  ((Real.exp (-(N : ℝ) * σ) *
    (∑ n ∈ Finset.Icc 1 (N - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) : ℝ) : ℂ)) := by
  classical
  intro N σ hN _hσ G_N
  let w : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ)
  let term : ℕ → ℕ → ℝ → ℂ := fun i j α =>
    (w i : ℂ) * (w j : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((i : ℤ) + (j : ℤ) - (N : ℤ) : ℤ) : ℂ) * (α : ℂ))
  have hterm : ∀ i j : ℕ, Continuous (term i j) := by
    intro i j
    dsimp only [term]
    fun_prop
  have hexpand :
      (fun α : ℝ =>
        ((G_N α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))) =
      (fun α : ℝ => ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, term i j α) := by
    funext α
    simp only [G_N, w, term, pow_two, Finset.sum_mul, Finset.mul_sum,
      Int.cast_sub, Int.cast_add, Int.cast_natCast]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((i : ℂ) + (j : ℂ) - (N : ℂ)) * (α : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (α : ℂ) +
       2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (α : ℂ)) +
       -2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ) by ring]
    simp only [Complex.exp_add]
    ring
  rw [hexpand]
  rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 N) (fun i _ =>
    (continuous_finsetSum (Finset.Icc 1 N) fun j _ => hterm i j).integrableOn_Icc)]
  have hinner :
      ∑ i ∈ Finset.Icc 1 N,
        MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
          (fun α => ∑ j ∈ Finset.Icc 1 N, term i j α) =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        (w i : ℂ) * (w j : ℂ) *
          (if ((i : ℤ) + (j : ℤ) - (N : ℤ) = 0) then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 N) (fun j _ => (hterm i j).integrableOn_Icc)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    rw [MeasureTheory.integral_const_mul, integralIntegerFrequency]
  rw [hinner]
  have hsub : Finset.Icc 1 (N - 1) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_right (Nat.sub_le N 1)
  rw [← Finset.sum_subset hsub]
  · have hpair :
        ∑ i ∈ Finset.Icc 1 (N - 1), ∑ j ∈ Finset.Icc 1 N,
          (w i : ℂ) * (w j : ℂ) *
            (if ((i : ℤ) + (j : ℤ) - (N : ℤ) = 0) then (1 : ℂ) else 0) =
        ∑ i ∈ Finset.Icc 1 (N - 1), (w i : ℂ) * (w (N - i) : ℂ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      have hmem : N - i ∈ Finset.Icc 1 N := by
        rw [Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single (N - i)]
      · have hzero : (i : ℤ) + ((N - i : ℕ) : ℤ) - (N : ℤ) = 0 := by omega
        simp [hzero]
      · intro j _ hjne
        have hne : (i : ℤ) + (j : ℤ) - (N : ℤ) ≠ 0 := by omega
        simp [hne]
      · intro hnot
        exact absurd hmem hnot
    rw [hpair]
    have hreal :
        ∀ i ∈ Finset.Icc 1 (N - 1),
          w i * w (N - i) =
            Real.exp (-(N : ℝ) * σ) *
              (ArithmeticFunction.vonMangoldt i * ArithmeticFunction.vonMangoldt (N - i)) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hiN : i ≤ N := by omega
      have hexp :
          Real.exp (-(i : ℝ) * σ) * Real.exp (-((N - i : ℕ) : ℝ) * σ) =
            Real.exp (-(N : ℝ) * σ) := by
        rw [← Real.exp_add, Nat.cast_sub hiN]
        congr 1
        ring
      dsimp only [w]
      rw [← hexp]
      ring
    have hsum_real :
        ∑ i ∈ Finset.Icc 1 (N - 1), (w i : ℂ) * (w (N - i) : ℂ) =
          ((∑ i ∈ Finset.Icc 1 (N - 1), w i * w (N - i) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hsum_real, Finset.sum_congr rfl hreal, ← Finset.mul_sum]
  · intro i hi hnot
    rw [Finset.mem_Icc] at hi hnot
    have hiN : i = N := by omega
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hne : (i : ℤ) + (j : ℤ) - (N : ℤ) ≠ 0 := by omega
    simp [hne]

open Finset ArithmeticFunction

private theorem primePower_card {n : ℕ} {q : Finset ℕ}
    (hq : ∀ m ∈ q, m ≤ n ∧ IsPrimePow m ∧ ¬Nat.Prime m) :
    q.card ≤ n.sqrt * Nat.log 2 n := by
  let pairs := Icc 1 n.sqrt ×ˢ Icc 1 (Nat.log 2 n)
  calc
    q.card ≤ (pairs.image fun x => x.1 ^ x.2).card := by
      apply card_le_card
      intro m hm
      obtain ⟨hmn, hpw, hnp⟩ := hq m hm
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpw
      have hk₂ : 2 ≤ k := by
        by_contra! h
        have : k = 1 := by omega
        exact hnp (by simpa [this] using hp)
      have hps := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos hk₂).trans hmn)
      have hklog := Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left hp.two_le k).trans hmn)
      exact mem_image.mpr ⟨(p, k), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hp.pos, hps⟩, mem_Icc.mpr ⟨hk, hklog⟩⟩, rfl⟩
    _ ≤ pairs.card := card_image_le
    _ = _ := by simp [pairs, Nat.card_Icc]

private theorem primePower_scale (n : ℕ) (hn : 0 < n) :
    ((n.sqrt * Nat.log 2 n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) * (2 * Real.log (n : ℝ)) := by
  have hs : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h : (n.sqrt : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
    simpa only [Real.sqrt_sq (Nat.cast_nonneg _)] using Real.sqrt_le_sqrt h
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  exact mul_le_mul hs (by nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)])
    (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

private theorem primePowerRemoval : (letI := Classical.propDecidable;
∀ (n : ℕ), 4 ≤ n → 2 ∣ n →
  let R_lam : ℝ :=
    ∑ a ∈ Finset.Icc 1 (n - 1),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a);
  let R_pri : ℝ :=
    ∑ p ∈ (Finset.Icc 2 (n - 2)).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p)),
      Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ);
  0 ≤ R_lam - R_pri ∧ R_lam - R_pri ≤ 4 * Real.sqrt (n : ℝ) * ((Real.log (n : ℝ)) ^ 3)) := by
  classical
  intro n hn _
  dsimp only
  let s := Icc 1 (n - 1)
  let primePair := fun a : ℕ => Nat.Prime a ∧ Nat.Prime (n - a)
  let t := @filter ℕ primePair (fun a => Classical.propDecidable (primePair a)) (Icc 2 (n - 2))
  let bad := fun a : ℕ => IsPrimePow a ∧ ¬Nat.Prime a
  let w := fun a : ℕ => vonMangoldt a * vonMangoldt (n - a)
  let c := Real.log (n : ℝ) ^ 2
  let f := fun a : ℕ => if bad a then c else 0
  have hf (a : ℕ) : 0 ≤ f a := by dsimp [f, c]; split <;> positivity
  have hpair : t = s.filter primePair := by
    ext a
    simp only [s, t, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨ha, han⟩, hp⟩
      exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨_, hp, hnp⟩
      exact ⟨⟨hp.two_le, by have := hnp.two_le; omega⟩, hp, hnp⟩
  have hprime :
      (∑ a ∈ t, Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ))
        = ∑ a ∈ s.filter primePair, w a := by
    rw [hpair]
    apply sum_congr rfl
    intro a ha
    obtain ⟨hp, hnp⟩ : primePair a := (mem_filter.mp ha).2
    simp only [w, vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hnp]
  let primeWeight := fun a : ℕ => Real.log (a : ℝ) * Real.log ((n - a : ℕ) : ℝ)
  change 0 ≤ (∑ a ∈ s, w a) - (∑ a ∈ t, primeWeight a) ∧
    (∑ a ∈ s, w a) - (∑ a ∈ t, primeWeight a) ≤ _
  rw [show (∑ a ∈ t, primeWeight a) = _ from hprime,
    ← sum_filter_add_sum_filter_not s primePair w, add_sub_cancel_left]
  refine ⟨sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg, ?_⟩
  have hreflect (a : ℕ) (ha : a ∈ s) : n - a ∈ s := by
    simp only [s, mem_Icc] at ha ⊢
    omega
  have hinv (a : ℕ) (ha : a ∈ s) : n - (n - a) = a := by
    simp only [s, mem_Icc] at ha
    omega
  have hsym : (∑ a ∈ s, f (n - a)) = ∑ a ∈ s, f a :=
    sum_bij' (fun a _ => n - a) (fun a _ => n - a) hreflect hreflect hinv hinv (fun _ _ => rfl)
  have hlog (a : ℕ) (ha : a ∈ s) : vonMangoldt a ≤ Real.log (n : ℝ) := by
    simp only [s, mem_Icc] at ha
    exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast show 0 < a by omega) (by exact_mod_cast show a ≤ n by omega))
  have hpoint (a : ℕ) (ha : a ∈ s.filter fun a => ¬primePair a) : w a ≤ f a + f (n - a) := by
    obtain ⟨ha, hnp⟩ := mem_filter.mp ha
    have hbound : w a ≤ c := by
      exact (mul_le_mul (hlog a ha) (hlog _ (hreflect a ha))
        vonMangoldt_nonneg (Real.log_natCast_nonneg n)).trans_eq (by simp [c, pow_two])
    by_cases h₁ : bad a
    · rw [show f a = c by simp [f, h₁]]
      exact hbound.trans (le_add_of_nonneg_right (hf (n - a)))
    by_cases h₂ : bad (n - a)
    · simpa [f, h₁, h₂] using hbound
    by_contra! h
    have hnz : w a ≠ 0 := ne_of_gt ((add_nonneg (hf a) (hf (n - a))).trans_lt h)
    have hpw : IsPrimePow a ∧ IsPrimePow (n - a) := by
      simpa only [w, mul_ne_zero_iff, vonMangoldt_ne_zero_iff] using hnz
    exact hnp ⟨by simpa [bad, hpw.1] using h₁, by simpa [bad, hpw.2] using h₂⟩
  have hcard : (s.filter bad).card ≤ n.sqrt * Nat.log 2 n := by
    apply primePower_card
    intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    simp only [s, mem_Icc] at ha
    exact ⟨by omega, hb⟩
  have hsum : (∑ a ∈ s, f a) = ((s.filter bad).card : ℝ) * c := by
    simp only [f, ← sum_filter, sum_const, nsmul_eq_mul]
  calc
    (∑ a ∈ s.filter (fun a => ¬primePair a), w a) ≤
        ∑ a ∈ s.filter (fun a => ¬primePair a), (f a + f (n - a)) := sum_le_sum hpoint
    _ ≤ ∑ a ∈ s, (f a + f (n - a)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => add_nonneg (hf a) (hf _))
    _ = 2 * (((s.filter bad).card : ℝ) * c) := by rw [sum_add_distrib, hsym, hsum]; ring
    _ ≤ 2 * ((Real.sqrt (n : ℝ) * (2 * Real.log (n : ℝ))) * c) := by
      gcongr
      exact (show ((s.filter bad).card : ℝ) ≤ ((n.sqrt * Nat.log 2 n : ℕ) : ℝ) by
        exact_mod_cast hcard).trans (primePower_scale n (by omega))
    _ = _ := by dsimp [c]; ring

private lemma mellinError (N : ℕ) (M R : ℝ → ℂ)
    (hMm : MeasureTheory.AEStronglyMeasurable M
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)))
    (hRm : MeasureTheory.AEStronglyMeasurable R
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)))
    (hMi : MeasureTheory.Integrable (fun α : ℝ => ‖M α‖ ^ 2)
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)))
    (hRi : MeasureTheory.Integrable (fun α : ℝ => ‖R α‖ ^ 2)
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))) :
    let μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1);
    ‖MeasureTheory.integral μ (fun α : ℝ =>
        ((M α + R α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))) -
      MeasureTheory.integral μ (fun α : ℝ =>
        ((M α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ)))‖ ≤
    2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
        Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
      MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2) := by
  intro μ
  let e : ℝ → ℂ := fun α =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))
  have he_norm : ∀ α : ℝ, ‖e α‖ = 1 := fun α => by
    have hEq : -2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ) =
        ((-2 * Real.pi * (N : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [e]; rw [hEq, Complex.norm_exp_ofReal_mul_I]
  have he_meas : MeasureTheory.AEStronglyMeasurable e μ :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hM2_int : MeasureTheory.Integrable (fun α : ℝ => (M α) ^ 2 * e α) μ :=
    hMi.mono' ((hMm.pow 2).mul he_meas) (Filter.Eventually.of_forall fun α => by
      rw [norm_mul, norm_pow, he_norm, mul_one])
  have hMR2_int : MeasureTheory.Integrable (fun α : ℝ => (M α + R α) ^ 2 * e α) μ :=
    ((hMi.const_mul 2).add (hRi.const_mul 2)).mono'
      (((hMm.add hRm).pow 2).mul he_meas)
      (Filter.Eventually.of_forall fun α => by
        rw [norm_mul, norm_pow, he_norm, mul_one]
        dsimp only [Pi.add_apply]
        have h1 : ‖M α + R α‖ ≤ ‖M α‖ + ‖R α‖ := norm_add_le _ _
        have h2 : ‖M α + R α‖ ^ 2 ≤ (‖M α‖ + ‖R α‖) ^ 2 := by
          nlinarith [norm_nonneg (M α + R α)]
        nlinarith [sq_nonneg (‖M α‖ - ‖R α‖)])
  have hMR_prod_int : MeasureTheory.Integrable (fun α : ℝ => ‖M α‖ * ‖R α‖) μ :=
    (hMi.add hRi).mono' (hMm.norm.mul hRm.norm) (Filter.Eventually.of_forall fun α => by
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      nlinarith [sq_nonneg (‖M α‖ - ‖R α‖)])
  have hdiff_sub :
      MeasureTheory.integral μ (fun α : ℝ => (M α + R α) ^ 2 * e α) -
        MeasureTheory.integral μ (fun α : ℝ => (M α) ^ 2 * e α) =
      MeasureTheory.integral μ (fun α : ℝ => (M α + R α) ^ 2 * e α - (M α) ^ 2 * e α) :=
    (MeasureTheory.integral_sub hMR2_int hM2_int).symm
  have hpt : ∀ α : ℝ,
      ‖(M α + R α) ^ 2 * e α - (M α) ^ 2 * e α‖ ≤ 2 * (‖M α‖ * ‖R α‖) + ‖R α‖ ^ 2 := fun α => by
    have hEq : (M α + R α) ^ 2 * e α - (M α) ^ 2 * e α =
        (2 * M α * R α + (R α) ^ 2) * e α := by ring
    rw [hEq, norm_mul, he_norm, mul_one]
    calc ‖2 * M α * R α + (R α) ^ 2‖
        ≤ ‖2 * M α * R α‖ + ‖(R α) ^ 2‖ := norm_add_le _ _
      _ = 2 * (‖M α‖ * ‖R α‖) + ‖R α‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]; ring
  have hdiff_norm_int : MeasureTheory.Integrable
      (fun α : ℝ => ‖(M α + R α) ^ 2 * e α - (M α) ^ 2 * e α‖) μ :=
    (hMR2_int.sub hM2_int).norm
  have hbound_int : MeasureTheory.Integrable (fun α : ℝ => 2 * (‖M α‖ * ‖R α‖) + ‖R α‖ ^ 2) μ :=
    (hMR_prod_int.const_mul 2).add hRi
  have htri :
      ‖MeasureTheory.integral μ (fun α : ℝ => (M α + R α) ^ 2 * e α) -
        MeasureTheory.integral μ (fun α : ℝ => (M α) ^ 2 * e α)‖ ≤
      2 * MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ * ‖R α‖) +
        MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2) := by
    rw [hdiff_sub]
    calc ‖MeasureTheory.integral μ (fun α : ℝ => (M α + R α) ^ 2 * e α - (M α) ^ 2 * e α)‖
        ≤ MeasureTheory.integral μ (fun α : ℝ => ‖(M α + R α) ^ 2 * e α - (M α) ^ 2 * e α‖) :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ MeasureTheory.integral μ (fun α : ℝ => 2 * (‖M α‖ * ‖R α‖) + ‖R α‖ ^ 2) :=
          MeasureTheory.integral_mono hdiff_norm_int hbound_int hpt
      _ = 2 * MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ * ‖R α‖) +
            MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2) := by
          rw [MeasureTheory.integral_add (hMR_prod_int.const_mul 2) hRi,
            MeasureTheory.integral_const_mul]
  have hMLp : MeasureTheory.MemLp (fun α => ‖M α‖) 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hMm.norm).2 hMi
  have hRLp : MeasureTheory.MemLp (fun α => ‖R α‖) 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hRm.norm).2 hRi
  have hCS : MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ * ‖R α‖) ≤
      Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
        Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) := by
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat] using hMLp)
      (by simpa only [ENNReal.ofReal_ofNat] using hRLp)
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h
  linarith

theorem Conjectures.Goldbach.ExploreDyadic2kZeroPairInterferencePositivityReduction : (letI := Classical.propDecidable;
∀ (k : ℕ) (δ C₁ : ℝ) (M R : ℝ → ℂ),
  4 ≤ k → 0 < δ → 0 ≤ C₁ →
  let N : ℕ := 2 ^ k;
  let σ : ℝ := 1 / (N : ℝ);
  let μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1);
  let G_N : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 N,
      (((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)));
  (∀ α ∈ Set.Icc (0 : ℝ) 1, G_N α = M α + R α) →
  MeasureTheory.AEStronglyMeasurable M μ →
  MeasureTheory.AEStronglyMeasurable R μ →
  MeasureTheory.Integrable (fun α : ℝ => ‖M α‖ ^ 2) μ →
  MeasureTheory.Integrable (fun α : ℝ => ‖R α‖ ^ 2) μ →
  δ * (N : ℝ) ≤
    Real.exp ((N : ℝ) * σ) *
      (MeasureTheory.integral μ (fun α : ℝ =>
        ((M α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ)))).re →
  Real.exp ((N : ℝ) * σ) *
    (2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
         Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
     MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) ≤
    C₁ * ((N : ℝ) ^ ((3 : ℝ) / 4)) * ((k : ℝ) ^ ((3 : ℝ) / 2)) →
  C₁ * ((N : ℝ) ^ ((3 : ℝ) / 4)) * ((k : ℝ) ^ ((3 : ℝ) / 2)) +
    4 * Real.sqrt (N : ℝ) * ((Real.log (N : ℝ)) ^ 3) < δ * (N : ℝ) →
  ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = N) := by
  classical
  intro k δ C₁ M R hk _ _ N σ μ G_N hEqG hMm hRm hMi hRi hMain hErr hThresh
  have hN4 : 4 ≤ N :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hEven : 2 ∣ N := by
    change 2 ∣ 2 ^ k
    exact dvd_pow_self 2 (by omega)
  have hσ : 0 < σ := by
    have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact one_div_pos.mpr hN
  let e : ℝ → ℂ := fun α =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))
  let I_G : ℂ := MeasureTheory.integral μ (fun α : ℝ => (M α + R α) ^ 2 * e α)
  let I_M : ℂ := MeasureTheory.integral μ (fun α : ℝ => (M α) ^ 2 * e α)
  have hIntegral : I_G = MeasureTheory.integral μ (fun α : ℝ => (G_N α) ^ 2 * e α) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun α hα => ?_
    rw [hEqG α hα]
  let R_lam : ℝ :=
    ∑ n ∈ Finset.Icc 1 (N - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)
  have hParseval : I_G = ((Real.exp (-(N : ℝ) * σ) * R_lam : ℝ) : ℂ) :=
    hIntegral.trans (laplaceParseval N σ (by omega) hσ)
  have hL2 : ‖I_G - I_M‖ ≤
      2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
          Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
        MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2) :=
    mellinError N M R hMm hRm hMi hRi
  have hRe : I_M.re - I_G.re ≤ ‖I_G - I_M‖ := by
    rw [← Complex.sub_re, norm_sub_rev]
    exact Complex.re_le_norm _
  have hCancel : Real.exp ((N : ℝ) * σ) * I_G.re = R_lam := by
    rw [hParseval, Complex.ofReal_re, ← mul_assoc, ← Real.exp_add]
    have hZero : (N : ℝ) * σ + -(N : ℝ) * σ = 0 := by ring
    rw [hZero, Real.exp_zero, one_mul]
  change δ * (N : ℝ) ≤ Real.exp ((N : ℝ) * σ) * I_M.re at hMain
  have hBound := (mul_le_mul_of_nonneg_left (hRe.trans hL2) (Real.exp_pos _).le).trans hErr
  rw [mul_sub, hCancel] at hBound
  let s := @Finset.filter ℕ (fun p => Nat.Prime p ∧ Nat.Prime (N - p))
    (fun _ => Classical.propDecidable _) (Finset.Icc 2 (N - 2))
  have hPP : R_lam - ∑ p ∈ s, Real.log (p : ℝ) * Real.log ((N - p : ℕ) : ℝ) ≤
      4 * Real.sqrt (N : ℝ) * ((Real.log (N : ℝ)) ^ 3) :=
    (primePowerRemoval N hN4 hEven).2
  have hPositive : 0 < ∑ p ∈ s, Real.log (p : ℝ) * Real.log ((N - p : ℕ) : ℝ) := by
    linarith
  have hNonempty : s.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Finset.sum_empty] at hPositive
    exact (lt_irrefl 0) hPositive
  obtain ⟨p, hp⟩ := hNonempty
  have hp' : p ∈ Finset.Icc 2 (N - 2) ∧ (Nat.Prime p ∧ Nat.Prime (N - p)) := by
    simpa only [s, Finset.mem_filter] using hp
  have hpN : p ≤ N := ((Finset.mem_Icc.mp hp'.1).2).trans (Nat.sub_le N 2)
  exact ⟨p, N - p, hp'.2.1, hp'.2.2, Nat.add_sub_of_le hpN⟩
