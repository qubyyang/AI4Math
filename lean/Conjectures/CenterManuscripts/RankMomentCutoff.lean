import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Computability.Partrec
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

open Set MeasureTheory
open scoped Topology

theorem Conjectures.CenterManuscripts.RankMomentCutoff : (by
  classical
  exact let B := fun (b : ℕ → ℤ) => ∀ n : ℕ, 0 < n → |b n| ≤ (n : ℤ)^2; let v := fun (N n : ℕ) (t : ℝ) => Real.exp (-(2 * Real.pi / Real.sqrt (N : ℝ)) * (n : ℝ) * t); let F := fun (N : ℕ) (b : ℕ → ℤ) (t : ℝ) => ∑' n : ℕ, (b (n+1) : ℝ) * v N (n+1) t; let I := fun (N j : ℕ) (b : ℕ → ℤ) => ∫ t in Set.Ioi (1 : ℝ), F N b t * Real.log t ^ j; let J := fun (N j K : ℕ) (b : ℕ → ℤ) => ∫ t in (1 : ℝ)..(K : ℝ), (∑ n ∈ Finset.range K, (b (n+1) : ℝ) * v N (n+1) t) * Real.log t ^ j; ∃ cut : ℕ × ℕ × ℕ → ℕ, Computable cut ∧ ∀ N j s : ℕ, 0 < N → let K := cut (N,j,s); 2 ≤ K ∧ ∀ b : ℕ → ℤ, B b → |I N j b - J N j K b| ≤ (1/2 : ℝ)^s) := by
  intro B v F I J
  -- A polynomial majorant from one term of the exponential series gives
  -- a closed-form cutoff for both tails in the rank moment.
  let d (N j : ℕ) := (N + 1) ^ (j + 5) * (j + 5) ^ (j + 5)
  let cut (u : ℕ × ℕ × ℕ) : ℕ := 3 * d u.1 u.2.1 * 2 ^ u.2.2 + 2
  have hpw : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hcut : Computable cut := by
    have hN : Primrec (fun u : ℕ × ℕ × ℕ => u.1 + 1) :=
      Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
    have hj : Primrec (fun u : ℕ × ℕ × ℕ => u.2.1 + 5) :=
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 5)
    have hd : Primrec (fun u : ℕ × ℕ × ℕ => d u.1 u.2.1) :=
      Primrec.nat_mul.comp (hpw.comp hN hj) (hpw.comp hj hj)
    have hs : Primrec (fun u : ℕ × ℕ × ℕ => 2 ^ u.2.2) :=
      hpw.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
    exact (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 3) hd) hs)
      (Primrec.const 2)).to_comp
  refine ⟨cut, hcut, ?_⟩
  intro N j s hN K
  have hK : 2 ≤ K := by
    change 2 ≤ 3 * d N j * 2 ^ s + 2
    omega
  refine ⟨hK, ?_⟩
  intro b hb
  let p := j + 5
  let H : ℝ := (N : ℝ) + 1
  let D : ℝ := (d N j : ℝ)
  have hD : D = H ^ p * (p : ℝ) ^ p := by simp [D, d, H, p]
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hH : 0 < H := by dsimp [H]; positivity
  have hroot : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hrootH : Real.sqrt (N : ℝ) ≤ H := by
    refine Real.sqrt_le_iff.mpr ⟨hH.le, ?_⟩
    dsimp [H]
    nlinarith [sq_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) N]
  have hc : 1 / H ≤ 2 * Real.pi / Real.sqrt (N : ℝ) := by
    apply (le_div_iff₀ hroot).2
    calc
      1 / H * Real.sqrt (N : ℝ) ≤ 1 / H * H :=
        mul_le_mul_of_nonneg_left hrootH (by positivity)
      _ = 1 := div_mul_cancel₀ 1 hH.ne'
      _ ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hK0 : (0 : ℝ) < (K : ℝ) := zero_lt_one.trans_le hK1
  let f (t : ℝ) (n : ℕ) : ℝ := (b (n+1) : ℝ) * v N (n+1) t
  let g (t : ℝ) (n : ℕ) : ℝ := f t n * Real.log t ^ j
  let w (n : ℕ) : ℝ := 1 / ((n+1 : ℕ) : ℝ) ^ 2
  let M (r t : ℝ) : ℝ := D / r * (t ^ 2)⁻¹
  have hwS : Summable w := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  have hw : HasSum w (Real.pi ^ 2 / 6) := by
    have ht := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
    have he : (∑' n, w n) = Real.pi ^ 2 / 6 := calc
      (∑' n, w n) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
        simpa [w] using ht
      _ = _ := hasSum_zeta_two.tsum_eq
    rw [← he]
    exact hwS.hasSum
  have hw3 : Real.pi ^ 2 / 6 ≤ 3 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos,
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_lt_four.le)]
  have hmajor (t : ℝ) (ht : 1 < t) (n : ℕ) (r : ℝ) (hr : 0 < r)
      (hra : r ≤ ((n+1 : ℕ) : ℝ) * t) :
      ‖f t n‖ * t ^ j ≤ M r t * w n := by
    let a : ℝ := ((n+1 : ℕ) : ℝ)
    let x : ℝ := a * t / H
    have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast (show 1 ≤ n + 1 by omega)
    have ha0 : 0 < a := zero_lt_one.trans_le ha
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hv0 : 0 < v N (n+1) t := Real.exp_pos _
    have hv : v N (n+1) t ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      change -(2 * Real.pi / Real.sqrt (N : ℝ)) * a * t ≤ -x
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ha0.le) ht0.le
      have he : x = 1 / H * a * t := by dsimp [x]; ring
      rw [he]
      linarith only [h]
    have hfac0 : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
    have hfac : (p.factorial : ℝ) ≤ (p : ℝ) ^ p := by
      exact_mod_cast Nat.factorial_le_pow p
    have hxp : x ^ p ≤ (p : ℝ) ^ p * Real.exp x := calc
      x ^ p ≤ Real.exp x * (p.factorial : ℝ) :=
        (div_le_iff₀ hfac0).mp (Real.pow_div_factorial_le_exp x hx0 p)
      _ ≤ Real.exp x * (p : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
      _ = (p : ℝ) ^ p * Real.exp x := mul_comm _ _
    have hscaled : (a * t) ^ p ≤ D * Real.exp x := by
      have he : H * x = a * t := by dsimp [x]; field_simp [hH.ne']
      calc
        (a * t) ^ p = H ^ p * x ^ p := by rw [← mul_pow, he]
        _ ≤ H ^ p * ((p : ℝ) ^ p * Real.exp x) :=
          mul_le_mul_of_nonneg_left hxp (by positivity)
        _ = D * Real.exp x := by rw [hD]; ring
    have he : v N (n+1) t * (a * t) ^ p ≤ D := calc
      v N (n+1) t * (a * t) ^ p ≤ (Real.exp x)⁻¹ * (a * t) ^ p :=
        mul_le_mul_of_nonneg_right hv (by positivity)
      _ ≤ (Real.exp x)⁻¹ * (D * Real.exp x) :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = D := by field_simp [(Real.exp_pos x).ne']
    have hcoeff : |(b (n+1) : ℝ)| ≤ a ^ 2 := by
      dsimp [a]
      exact_mod_cast hb (n+1) (Nat.succ_pos n)
    have hf : ‖f t n‖ ≤ a ^ 2 * v N (n+1) t := by
      change ‖(b (n+1) : ℝ) * v N (n+1) t‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hv0]
      exact mul_le_mul_of_nonneg_right hcoeff hv0.le
    have hmul : ‖f t n‖ * t ^ j * (r * t ^ 2 * a ^ 2) ≤ D := calc
      _ ≤ (a ^ 2 * v N (n+1) t) * t ^ j * ((a*t) * t ^ 2 * a ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hra (by positivity)) (by positivity))
          (by positivity) (by positivity)
      _ = v N (n+1) t * (a ^ 5 * t ^ j * t ^ 3) := by ring
      _ ≤ v N (n+1) t * (a ^ 5 * t ^ j * t ^ 3) * (a ^ j * t ^ 2) :=
        le_mul_of_one_le_right (by positivity)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ ht.le))
      _ = v N (n+1) t * (a * t) ^ p := by
        dsimp [p]
        rw [pow_add, mul_pow, mul_pow]
        ring
      _ ≤ D := he
    calc
      ‖f t n‖ * t ^ j ≤ D / (r * t ^ 2 * a ^ 2) :=
        (le_div_iff₀ (by positivity)).2 hmul
      _ = M r t * w n := by
        change D / (r * t ^ 2 * a ^ 2) = D / r * (t ^ 2)⁻¹ * (1 / a ^ 2)
        field_simp [hr.ne', ht0.ne', ha0.ne']
  have hprod (t : ℝ) (ht : 1 < t) (n : ℕ) :
      1 ≤ ((n+1 : ℕ) : ℝ) * t :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n + 1 by omega)) ht.le
  have hfS (t : ℝ) (ht : 1 < t) : Summable (f t) := by
    apply (hwS.mul_left (M 1 t)).of_norm_bounded
    intro n
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ht.le)).trans
      (hmajor t ht n 1 zero_lt_one (hprod t ht n))
  have hgS (t : ℝ) (ht : 1 < t) : Summable (g t) := (hfS t ht).mul_right _
  have hgmajor (t : ℝ) (ht : 1 < t) (n : ℕ) (r : ℝ) (hr : 0 < r)
      (hra : r ≤ ((n+1 : ℕ) : ℝ) * t) :
      ‖g t n‖ ≤ M r t * w n := by
    have hl : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hp : Real.log t ^ j ≤ t ^ j :=
      pow_le_pow_left₀ hl (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)]) j
    change ‖f t n * Real.log t ^ j‖ ≤ _
    have hnorm : ‖Real.log t ^ j‖ = Real.log t ^ j := by
      exact (Real.norm_eq_abs _).trans (abs_of_nonneg (pow_nonneg hl j))
    rw [norm_mul, hnorm]
    exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (hmajor t ht n r hr hra)
  have hsum (t : ℝ) (ht : 1 < t) (k : ℕ) (r : ℝ) (hr : 0 < r)
      (hra : ∀ n : ℕ, r ≤ ((n+k+1 : ℕ) : ℝ) * t) :
      ‖∑' n : ℕ, g t (n+k)‖ ≤ 3 * D / r * (t ^ 2)⁻¹ := by
    have hm : 0 ≤ M r t := by dsimp [M]; positivity
    calc
      _ ≤ M r t * (Real.pi ^ 2 / 6) := by
        apply tsum_of_norm_bounded (hw.mul_left (M r t))
        intro n
        refine (hgmajor t ht (n+k) r hr (hra n)).trans ?_
        apply mul_le_mul_of_nonneg_left _ hm
        apply div_le_div_of_nonneg_left (by norm_num)
        · positivity
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast (show n + 1 ≤ n + k + 1 by omega)) 2
      _ ≤ M r t * 3 := mul_le_mul_of_nonneg_left hw3 hm
      _ = _ := by dsimp [M]; ring
  let μ := volume.restrict (Ioi (1 : ℝ))
  let A (t : ℝ) := (∑' n, f t n) * Real.log t ^ j
  let P (t : ℝ) := (∑ n ∈ Finset.range K, f t n) * Real.log t ^ j
  let Q := (Ioc (1 : ℝ) (K : ℝ)).indicator P
  have hAeq (t : ℝ) : A t = ∑' n, g t n := by
    change (∑' n, f t n) * Real.log t ^ j = ∑' n, f t n * Real.log t ^ j
    rw [tsum_mul_right]
  have hPeq (t : ℝ) : P t = ∑ n ∈ Finset.range K, g t n := by
    exact Finset.sum_mul _ _ _
  have hae : ∀ᵐ t ∂μ, t ∈ Ioi (1 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hfinite (k : ℕ) : Continuous (fun t => ∑ n ∈ Finset.range k, f t n) := by
    dsimp [f, v]
    fun_prop
  have hAmeas : AEMeasurable A μ := by
    have hFmeas : AEMeasurable (fun t => ∑' n, f t n) μ := by
      refine aemeasurable_of_tendsto_metrizable_ae'
        (fun k => (hfinite k).measurable.aemeasurable) ?_
      filter_upwards [hae] with t ht
      exact (hfS t ht).hasSum.tendsto_sum_nat
    exact hFmeas.mul ((Real.measurable_log.pow_const j).aemeasurable)
  have hpow : (fun t : ℝ => t ^ (-2 : ℝ)) = (fun t : ℝ => (t ^ 2)⁻¹) := by
    funext t
    rw [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat]
  have hint : Integrable (fun t : ℝ => (t ^ 2)⁻¹) μ := by
    rw [← hpow]
    exact integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one
  have hint1 : (∫ t : ℝ, (t ^ 2)⁻¹ ∂μ) = 1 := by
    have h := integral_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one
    rw [hpow] at h
    calc
      _ = -(1 : ℝ) ^ ((-2 : ℝ) + 1) / ((-2 : ℝ) + 1) := h
      _ = 1 := by norm_num [Real.one_rpow]
  have hAint : Integrable A μ := by
    refine (hint.const_mul (3 * D)).mono' hAmeas.aestronglyMeasurable ?_
    filter_upwards [hae] with t ht
    change 1 < t at ht
    rw [hAeq]
    simpa using hsum t ht 0 1 zero_lt_one (fun n => by simpa using hprod t ht n)
  have hPcont : ContinuousOn P (Icc (1 : ℝ) (K : ℝ)) := by
    change ContinuousOn (fun t => (∑ n ∈ Finset.range K, f t n) * Real.log t ^ j) _
    have hlog : ContinuousOn Real.log (Icc (1 : ℝ) (K : ℝ)) := by
      apply ContinuousOn.log (f := fun t : ℝ => t) continuous_id.continuousOn
      intro t ht
      have ht1 : (1 : ℝ) ≤ t := ht.1
      exact (zero_lt_one.trans_le ht1).ne'
    exact (hfinite K).continuousOn.mul (hlog.pow j)
  have hQint : Integrable Q μ := by
    have hPI : IntegrableOn P (Ioc (1 : ℝ) (K : ℝ)) :=
      hPcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (hPI.integrable_indicator measurableSet_Ioc).mono_measure Measure.restrict_le_self
  have hQeq : (∫ t, Q t ∂μ) = ∫ t in (1 : ℝ)..(K : ℝ), P t := by
    rw [intervalIntegral.integral_of_le hK1]
    change (∫ t, (Ioc (1 : ℝ) (K : ℝ)).indicator P t ∂μ) = _
    rw [integral_indicator measurableSet_Ioc]
    have hsub : Ioc (1 : ℝ) (K : ℝ) ⊆ Ioi (1 : ℝ) := fun _ ht => ht.1
    simp only [μ, Measure.restrict_restrict_of_subset hsub]
  have herror : ∀ᵐ t ∂μ, ‖A t - Q t‖ ≤ 3 * D / (K : ℝ) * (t ^ 2)⁻¹ := by
    filter_upwards [hae] with t ht
    change 1 < t at ht
    by_cases htK : t ≤ (K : ℝ)
    · have hmem : t ∈ Ioc (1 : ℝ) (K : ℝ) := ⟨ht, htK⟩
      have hsplit := (hgS t ht).sum_add_tsum_nat_add K
      change ‖A t - (Ioc (1 : ℝ) (K : ℝ)).indicator P t‖ ≤ _
      rw [indicator_of_mem hmem, hAeq, hPeq, ← hsplit, add_sub_cancel_left]
      apply hsum t ht K (K : ℝ) hK0
      intro n
      have hle : (K : ℝ) ≤ ((n+K+1 : ℕ) : ℝ) := by
        exact_mod_cast (show K ≤ n + K + 1 by omega)
      exact hle.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ht.le)
    · have hmem : t ∉ Ioc (1 : ℝ) (K : ℝ) := fun hm => htK hm.2
      change ‖A t - (Ioc (1 : ℝ) (K : ℝ)).indicator P t‖ ≤ _
      rw [indicator_of_notMem hmem, sub_zero, hAeq]
      have ht' : (K : ℝ) ≤ t := (lt_of_not_ge htK).le
      have hlarge (n : ℕ) : (K : ℝ) ≤ ((n + 0 + 1 : ℕ) : ℝ) * t := by
        have hn : (1 : ℝ) ≤ ((n + 0 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n + 0 + 1 by omega)
        exact ht'.trans (le_mul_of_one_le_left (zero_lt_one.trans ht).le hn)
      simpa only [Nat.add_zero] using hsum t ht 0 (K : ℝ) hK0 hlarge
  have hsize : 3 * D * (2 : ℝ) ^ s ≤ (K : ℝ) := by
    dsimp only [D]
    exact_mod_cast (show 3 * d N j * 2 ^ s ≤ K by
      change 3 * d N j * 2 ^ s ≤ 3 * d N j * 2 ^ s + 2
      omega)
  change |(∫ t, A t ∂μ) - (∫ t in (1 : ℝ)..(K : ℝ), P t)| ≤ _
  rw [← hQeq, ← integral_sub hAint hQint, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t : ℝ, (3 * D / (K : ℝ)) * (t ^ 2)⁻¹ ∂μ :=
      norm_integral_le_of_norm_le (hint.const_mul _) herror
    _ = 3 * D / (K : ℝ) := by rw [integral_const_mul, hint1, mul_one]
    _ ≤ (1 / 2 : ℝ) ^ s := by
      rw [div_pow, one_pow]
      exact (div_le_div_iff₀ hK0 (pow_pos (by norm_num) _)).2 (by simpa using hsize)
