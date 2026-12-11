import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private lemma halasz_norm_sub_sq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    1 - (z * starRingEnd ℂ w).re = (1 / 2) * ‖z - w‖ ^ 2 := by
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at this
    exact this.symm
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [hw, one_pow, Complex.normSq_apply] at this
    exact this.symm
  have hsub : ‖z - w‖ ^ 2 = (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  have hre : (z * starRingEnd ℂ w).re = z.re * w.re + z.im * w.im := by
    simp [Complex.mul_re]
  rw [hsub, hre]
  linarith

private lemma halasz_cs_finset {α : Type*} (S : Finset α) (a b : α → ℝ) :
    (∑ x ∈ S, a x * b x) ^ 2 ≤ (∑ x ∈ S, a x ^ 2) * (∑ x ∈ S, b x ^ 2) := by
  have hnn : (0 : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ S, (a x * b y - a y * b x) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp :
      (∑ x ∈ S, ∑ y ∈ S, (a x * b y - a y * b x) ^ 2) =
      2 * (∑ x ∈ S, a x ^ 2) * (∑ y ∈ S, b y ^ 2) - 2 * (∑ x ∈ S, a x * b x) ^ 2 := by
    have h1 : ∀ x ∈ S,
        (∑ y ∈ S, (a x * b y - a y * b x) ^ 2) =
        a x ^ 2 * (∑ y ∈ S, b y ^ 2) - 2 * (a x * b x) * (∑ y ∈ S, a y * b y) +
          b x ^ 2 * (∑ y ∈ S, a y ^ 2) := by
      intro x _
      have hsub : ∀ y ∈ S, (a x * b y - a y * b x) ^ 2 =
          a x ^ 2 * b y ^ 2 - 2 * (a x * b x) * (a y * b y) + b x ^ 2 * a y ^ 2 :=
        fun y _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : (∑ x ∈ S, 2 * (a x * b x)) = 2 * ∑ x ∈ S, a x * b x := by
      rw [← Finset.mul_sum]
    rw [h2]
    ring
  rw [hexp] at hnn
  linarith

theorem Conjectures.Goldbach.SynthHalaszPretentiousDistanceTriangleInequality : (letI := Classical.propDecidable;
∀ (P : Finset ℕ) (f g h : ℕ → ℂ), (∀ p ∈ P, 0 < p) → (∀ p ∈ P, ‖f p‖ = 1 ∧ ‖g p‖ = 1 ∧ ‖h p‖ = 1) → let D2 : (ℕ → ℂ) → (ℕ → ℂ) → ℝ := fun u v => Finset.sum P (fun p => (1 - (u p * starRingEnd ℂ (v p)).re) / (p : ℝ)); D2 f g = (1 / 2) * Finset.sum P (fun p => ‖f p - g p‖ ^ 2 / (p : ℝ)) ∧ 0 ≤ D2 f g ∧ Real.sqrt (D2 f h) ≤ Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) := by
  intro P f g h hP hunit D2
  have hD2_eq : ∀ u v : ℕ → ℂ, (∀ p ∈ P, ‖u p‖ = 1) → (∀ p ∈ P, ‖v p‖ = 1) →
      D2 u v = (1 / 2) * Finset.sum P (fun p => ‖u p - v p‖ ^ 2 / (p : ℝ)) := by
    intro u v hu hv
    dsimp only [D2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [halasz_norm_sub_sq (hu p hp) (hv p hp)]
    ring
  have hfg : D2 f g = (1 / 2) * Finset.sum P (fun p => ‖f p - g p‖ ^ 2 / (p : ℝ)) :=
    hD2_eq f g (fun p hp => (hunit p hp).1) (fun p hp => (hunit p hp).2.1)
  have hgh : D2 g h = (1 / 2) * Finset.sum P (fun p => ‖g p - h p‖ ^ 2 / (p : ℝ)) :=
    hD2_eq g h (fun p hp => (hunit p hp).2.1) (fun p hp => (hunit p hp).2.2)
  have hfh : D2 f h = (1 / 2) * Finset.sum P (fun p => ‖f p - h p‖ ^ 2 / (p : ℝ)) :=
    hD2_eq f h (fun p hp => (hunit p hp).1) (fun p hp => (hunit p hp).2.2)
  have hfg_nn : 0 ≤ D2 f g := by
    rw [hfg]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p hp => ?_)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (hP p hp)
    positivity
  have hgh_nn : 0 ≤ D2 g h := by
    rw [hgh]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p hp => ?_)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (hP p hp)
    positivity
  refine ⟨hfg, hfg_nn, ?_⟩
  let a : ℕ → ℝ := fun p => ‖f p - g p‖ / Real.sqrt (2 * (p : ℝ))
  let b : ℕ → ℝ := fun p => ‖g p - h p‖ / Real.sqrt (2 * (p : ℝ))
  let c : ℕ → ℝ := fun p => ‖f p - h p‖ / Real.sqrt (2 * (p : ℝ))
  have ha_sq : ∑ p ∈ P, a p ^ 2 = D2 f g := by
    rw [hfg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt hp_nn]
    ring
  have hb_sq : ∑ p ∈ P, b p ^ 2 = D2 g h := by
    rw [hgh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt hp_nn]
    ring
  have hc_sq : ∑ p ∈ P, c p ^ 2 = D2 f h := by
    rw [hfh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
    dsimp only [c]
    rw [div_pow, Real.sq_sqrt hp_nn]
    ring
  have hc_le : ∀ p ∈ P, c p ^ 2 ≤ (a p + b p) ^ 2 := by
    intro p hp
    have htri : ‖f p - h p‖ ≤ ‖f p - g p‖ + ‖g p - h p‖ := by
      have : f p - h p = (f p - g p) + (g p - h p) := by ring
      rw [this]
      exact norm_add_le _ _
    have hdiv : c p ≤ a p + b p := by
      dsimp only [a, b, c]
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)
    have hc_nn : 0 ≤ c p := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hcs := halasz_cs_finset P a b
  rw [ha_sq, hb_sq] at hcs
  have hprod_le : ∑ p ∈ P, a p * b p ≤ Real.sqrt (D2 f g) * Real.sqrt (D2 g h) := by
    have hsq : (∑ p ∈ P, a p * b p) ^ 2 ≤ (Real.sqrt (D2 f g) * Real.sqrt (D2 g h)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hfg_nn, Real.sq_sqrt hgh_nn]
      exact hcs
    nlinarith [mul_nonneg (Real.sqrt_nonneg (D2 f g)) (Real.sqrt_nonneg (D2 g h))]
  have hfh_le : D2 f h ≤ (Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) ^ 2 := by
    have hsum_le : ∑ p ∈ P, c p ^ 2 ≤ ∑ p ∈ P, (a p + b p) ^ 2 := Finset.sum_le_sum hc_le
    have hexp : ∑ p ∈ P, (a p + b p) ^ 2 =
        (∑ p ∈ P, a p ^ 2) + 2 * (∑ p ∈ P, a p * b p) + (∑ p ∈ P, b p ^ 2) := by
      have hpt : ∀ p ∈ P, (a p + b p) ^ 2 = a p ^ 2 + 2 * (a p * b p) + b p ^ 2 := fun p _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hc_sq, hexp, ha_sq, hb_sq] at hsum_le
    have hsq_rhs : (Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) ^ 2 =
        D2 f g + 2 * (Real.sqrt (D2 f g) * Real.sqrt (D2 g h)) + D2 g h := by
      have h1 := Real.sq_sqrt hfg_nn
      have h2 := Real.sq_sqrt hgh_nn
      nlinarith
    linarith
  calc Real.sqrt (D2 f h)
      ≤ Real.sqrt ((Real.sqrt (D2 f g) + Real.sqrt (D2 g h)) ^ 2) := Real.sqrt_le_sqrt hfh_le
    _ = Real.sqrt (D2 f g) + Real.sqrt (D2 g h) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
