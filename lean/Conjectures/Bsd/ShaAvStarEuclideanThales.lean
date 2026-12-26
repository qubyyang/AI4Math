import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanThales : (((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), dist ((2 : ℝ)⁻¹ • (x + y)) x = dist x y / 2 ∧ dist ((2 : ℝ)⁻¹ • (x + y)) y = dist x y / 2 ∧ dist ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 = (dist x y / 2) ^ 2 + (@Inner.inner ℝ E _ (z - x) (z - y)) ∧ p.d ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 = (dist x y / 2) ^ 2 + (@Inner.inner ℝ E _ (z - x) (z - y))) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), ((@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔ dist ((2 : ℝ)⁻¹ • (x + y)) z = dist x y / 2) ∧ ((@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔ dist ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 = (dist x y / 2) ^ 2) ∧ ((@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔ p.d ((2 : ℝ)⁻¹ • (x + y)) z = dist x y / 2) ∧ ((@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((2 : ℝ)⁻¹ • (x + y)) z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) / 2)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), ((@Inner.inner ℝ E _ (z - x) (z - y)) < 0 ↔ dist ((2 : ℝ)⁻¹ • (x + y)) z < dist x y / 2) ∧ (0 < (@Inner.inner ℝ E _ (z - x) (z - y)) ↔ dist x y / 2 < dist ((2 : ℝ)⁻¹ • (x + y)) z) ∧ dist x z ^ 2 + dist y z ^ 2 = dist x y ^ 2 + 2 * (@Inner.inner ℝ E _ (z - x) (z - y)) ∧ ((@Inner.inner ℝ E _ (z - x) (z - y)) = 0 → dist x z ^ 2 + dist y z ^ 2 = dist x y ^ 2 ∧ p.d x z ^ 2 + p.d y z ^ 2 = dist x y ^ 2)))) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  have hreal2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y (Fin 2))
        (wire (Fin 2) ℚ) = dist x y * Real.log 2 := by
    intro E _ _ p hd x y
    rw [hreal p hd x y]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have habs_half : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := abs_of_pos (by norm_num)
  have hthales : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x y z : E),
      dist ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 =
        (dist x y / 2) ^ 2 + @Inner.inner ℝ E _ (z - x) (z - y) := by
    intro E _ _ x y z
    have hadd := norm_add_sq_real (z - x) (z - y)
    have hsub := norm_sub_sq_real (z - x) (z - y)
    have hmz : dist ((2 : ℝ)⁻¹ • (x + y)) z =
        (2 : ℝ)⁻¹ * ‖(z - x) + (z - y)‖ := by
      rw [dist_eq_norm]
      have emid : (2 : ℝ)⁻¹ • (x + y) - z =
          -((2 : ℝ)⁻¹ • ((z - x) + (z - y))) := by module
      rw [emid, norm_neg, norm_smul, Real.norm_eq_abs, habs_half]
    have hxy : dist x y = ‖(z - x) - (z - y)‖ := by
      rw [dist_eq_norm]
      have ediff : x - y = -((z - x) - (z - y)) := by abel
      rw [ediff, norm_neg]
    have hmz_sq : dist ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 =
        ‖(z - x) + (z - y)‖ ^ 2 / 4 := by
      rw [hmz]
      ring
    have hxy_sq : (dist x y / 2) ^ 2 = ‖(z - x) - (z - y)‖ ^ 2 / 4 := by
      rw [hxy]
      ring
    rw [hmz_sq, hxy_sq]
    linarith [hadd, hsub]
  have hsq_eq : ∀ {lhs rhs : ℝ}, 0 ≤ lhs → 0 ≤ rhs →
      (lhs ^ 2 = rhs ^ 2 ↔ lhs = rhs) := by
    intro lhs rhs hlhs hrhs
    constructor
    · intro hsq
      have hfac : (lhs - rhs) * (lhs + rhs) = 0 := by
        ring_nf
        linarith [hsq]
      rcases mul_eq_zero.mp hfac with hsub | hadd <;> linarith [hlhs, hrhs]
    · intro heq
      rw [heq]
  have hsq_lt : ∀ {lhs rhs : ℝ}, 0 ≤ lhs → 0 ≤ rhs →
      (lhs ^ 2 < rhs ^ 2 ↔ lhs < rhs) := by
    intro lhs rhs hlhs hrhs
    constructor
    · intro hsq
      by_contra hnot
      have hle : rhs ≤ lhs := not_lt.mp hnot
      have hm : 0 ≤ (lhs - rhs) * (lhs + rhs) :=
        mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hlhs hrhs)
      have heq : lhs ^ 2 - rhs ^ 2 = (lhs - rhs) * (lhs + rhs) := by ring
      linarith
    · intro hlt
      have hm : 0 < (rhs - lhs) * (rhs + lhs) :=
        mul_pos (sub_pos.mpr hlt) (by linarith)
      have heq : rhs ^ 2 - lhs ^ 2 = (rhs - lhs) * (rhs + lhs) := by ring
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y z
    have hmx : dist ((2 : ℝ)⁻¹ • (x + y)) x = dist x y / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have ex : (2 : ℝ)⁻¹ • (x + y) - x = -((2 : ℝ)⁻¹ • (x - y)) := by module
      rw [ex, norm_neg, norm_smul, Real.norm_eq_abs, habs_half]
      ring
    have hmy : dist ((2 : ℝ)⁻¹ • (x + y)) y = dist x y / 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have ey : (2 : ℝ)⁻¹ • (x + y) - y = (2 : ℝ)⁻¹ • (x - y) := by module
      rw [ey, norm_smul, Real.norm_eq_abs, habs_half]
      ring
    have ht := hthales x y z
    refine ⟨hmx, hmy, ht, ?_⟩
    rw [hd]
    exact ht
  · intro E _ _ p hd x y z
    have ht := hthales x y z
    have hm_nn : 0 ≤ dist ((2 : ℝ)⁻¹ • (x + y)) z := dist_nonneg
    have hr_nn : 0 ≤ dist x y / 2 := div_nonneg dist_nonneg (by norm_num)
    have hsq : (@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔
        dist ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 = (dist x y / 2) ^ 2 := by
      constructor <;> intro hcond <;> linarith [ht]
    have hdist : (@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔
        dist ((2 : ℝ)⁻¹ • (x + y)) z = dist x y / 2 :=
      hsq.trans (hsq_eq hm_nn hr_nn)
    have hpd : (@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔
        p.d ((2 : ℝ)⁻¹ • (x + y)) z = dist x y / 2 := by
      rw [hd]
      exact hdist
    have hwire : (@Inner.inner ℝ E _ (z - x) (z - y)) = 0 ↔
        FlexPrice.real p.price.toFlexPrice
          (Layout.wire ((2 : ℝ)⁻¹ • (x + y)) z (Fin 2)) (wire (Fin 2) ℚ) =
        FlexPrice.real p.price.toFlexPrice
          (Layout.wire x y (Fin 2)) (wire (Fin 2) ℚ) / 2 := by
      rw [hreal2 p hd ((2 : ℝ)⁻¹ • (x + y)) z, hreal2 p hd x y]
      refine hdist.trans ⟨fun hval => by rw [hval]; ring, fun hval => ?_⟩
      apply mul_right_cancel₀ (ne_of_gt hlogpos)
      rw [hval]
      ring
    exact ⟨hdist, hsq, hpd, hwire⟩
  · intro E _ _ p hd x y z
    have ht := hthales x y z
    have hm_nn : 0 ≤ dist ((2 : ℝ)⁻¹ • (x + y)) z := dist_nonneg
    have hr_nn : 0 ≤ dist x y / 2 := div_nonneg dist_nonneg (by norm_num)
    have hlt_sq : (@Inner.inner ℝ E _ (z - x) (z - y)) < 0 ↔
        dist ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 < (dist x y / 2) ^ 2 := by
      constructor <;> intro hcond <;> linarith [ht]
    have hgt_sq : 0 < (@Inner.inner ℝ E _ (z - x) (z - y)) ↔
        (dist x y / 2) ^ 2 < dist ((2 : ℝ)⁻¹ • (x + y)) z ^ 2 := by
      constructor <;> intro hcond <;> linarith [ht]
    have hlaw : dist x z ^ 2 + dist y z ^ 2 =
        dist x y ^ 2 + 2 * (@Inner.inner ℝ E _ (z - x) (z - y)) := by
      have hsub := norm_sub_sq_real (z - x) (z - y)
      have hxz : dist x z = ‖z - x‖ := by
        rw [dist_eq_norm]
        have exz : x - z = -(z - x) := by abel
        rw [exz, norm_neg]
      have hyz : dist y z = ‖z - y‖ := by
        rw [dist_eq_norm]
        have eyz : y - z = -(z - y) := by abel
        rw [eyz, norm_neg]
      have hxy : dist x y = ‖(z - x) - (z - y)‖ := by
        rw [dist_eq_norm]
        have exy : x - y = -((z - x) - (z - y)) := by abel
        rw [exy, norm_neg]
      rw [hxz, hyz, hxy]
      linarith [hsub]
    refine ⟨hlt_sq.trans (hsq_lt hm_nn hr_nn), hgt_sq.trans (hsq_lt hr_nn hm_nn),
      hlaw, ?_⟩
    intro hzero
    have hpyth : dist x z ^ 2 + dist y z ^ 2 = dist x y ^ 2 := by
      linarith [hlaw, hzero]
    refine ⟨hpyth, ?_⟩
    rw [hd, hd]
    exact hpyth
