import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanBessel : (((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), ‖y‖ = 1 → ‖z‖ = 1 → (@Inner.inner ℝ E _ y z) = 0 → (@Inner.inner ℝ E _ (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) y) = 0 ∧ (@Inner.inner ℝ E _ (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) z) = 0 ∧ ‖x‖ ^ 2 = (@Inner.inner ℝ E _ x y) ^ 2 + (@Inner.inner ℝ E _ x z) ^ 2 + ‖(x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z)‖ ^ 2 ∧ (@Inner.inner ℝ E _ x y) ^ 2 + (@Inner.inner ℝ E _ x z) ^ 2 ≤ ‖x‖ ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), ‖y‖ = 1 → ‖z‖ = 1 → (@Inner.inner ℝ E _ y z) = 0 → ∀ (s t : ℝ), dist x (s • y + t • z) ^ 2 = dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ^ 2 + (s - (@Inner.inner ℝ E _ x y)) ^ 2 + (t - (@Inner.inner ℝ E _ x z)) ^ 2 ∧ dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ≤ dist x (s • y + t • z) ∧ p.d x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ≤ p.d x (s • y + t • z) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x (s • y + t • z) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), ‖y‖ = 1 → ‖z‖ = 1 → (@Inner.inner ℝ E _ y z) = 0 → dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ^ 2 = ‖x‖ ^ 2 - (@Inner.inner ℝ E _ x y) ^ 2 - (@Inner.inner ℝ E _ x z) ^ 2 ∧ ‖((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z)‖ ^ 2 = (@Inner.inner ℝ E _ x y) ^ 2 + (@Inner.inner ℝ E _ x z) ^ 2 ∧ (@Inner.inner ℝ E _ ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z)) = 0 ∧ p.d x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ^ 2 = ‖x‖ ^ 2 - (@Inner.inner ℝ E _ x y) ^ 2 - (@Inner.inner ℝ E _ x z) ^ 2))) := by
  have hnorm_smul_sq : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (c : ℝ) (v : E), ‖v‖ = 1 → ‖c • v‖ ^ 2 = c ^ 2 := by
    intro E _ _ c v hv
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  have hortho_sq : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (y z : E), ‖y‖ = 1 → ‖z‖ = 1 → (@Inner.inner ℝ E _ y z) = 0 →
      ∀ (c d : ℝ), ‖c • y + d • z‖ ^ 2 = c ^ 2 + d ^ 2 := by
    intro E _ _ y z hy hz hyz c d
    rw [norm_add_sq_real, hnorm_smul_sq c y hy, hnorm_smul_sq d z hz,
      real_inner_smul_left, real_inner_smul_right, hyz]
    ring
  have hres_orth : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x y z : E), ‖y‖ = 1 → ‖z‖ = 1 → (@Inner.inner ℝ E _ y z) = 0 →
      (@Inner.inner ℝ E _ (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) y) = 0 ∧
      (@Inner.inner ℝ E _ (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) z) = 0 := by
    intro E _ _ x y z hy hz hyz
    have hzy : @Inner.inner ℝ E _ z y = 0 := by rw [real_inner_comm, hyz]
    have hyy : @Inner.inner ℝ E _ y y = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
    have hzz : @Inner.inner ℝ E _ z z = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
    constructor
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hyy, hzy]
      ring
    · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hyz, hzz]
      ring
  have hpyth_all : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x y z : E), ‖y‖ = 1 → ‖z‖ = 1 → (@Inner.inner ℝ E _ y z) = 0 →
      (@Inner.inner ℝ E _ ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z)
        (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z)) = 0 ∧
      ‖x‖ ^ 2 = (@Inner.inner ℝ E _ x y) ^ 2 + (@Inner.inner ℝ E _ x z) ^ 2 +
        ‖x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z‖ ^ 2 := by
    intro E _ _ x y z hy hz hyz
    obtain ⟨hry, hrz⟩ := hres_orth x y z hy hz hyz
    have hyr : @Inner.inner ℝ E _ y
        (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) = 0 := by
      rw [real_inner_comm, hry]
    have hzr : @Inner.inner ℝ E _ z
        (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) = 0 := by
      rw [real_inner_comm, hrz]
    have hur : @Inner.inner ℝ E _ ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z)
        (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hyr, hzr]
      ring
    have hx : x = ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) +
        (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) := by
      abel
    refine ⟨hur, ?_⟩
    calc
      ‖x‖ ^ 2
          = ‖((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) +
              (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z)‖ ^ 2 := by
                rw [← hx]
      _ = ‖(@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z‖ ^ 2 +
            2 * (@Inner.inner ℝ E _ ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z)
              (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z)) +
            ‖x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z‖ ^ 2 :=
              norm_add_sq_real _ _
      _ = (@Inner.inner ℝ E _ x y) ^ 2 + (@Inner.inner ℝ E _ x z) ^ 2 +
            ‖x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z‖ ^ 2 := by
              rw [hortho_sq y z hy hz hyz, hur]
              ring
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ _ x y z hy hz hyz
    obtain ⟨hry, hrz⟩ := hres_orth x y z hy hz hyz
    obtain ⟨_, hpyth⟩ := hpyth_all x y z hy hz hyz
    refine ⟨hry, hrz, hpyth, ?_⟩
    nlinarith [hpyth, sq_nonneg ‖x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z‖]
  · intro E _ _ p hd x y z hy hz hyz s t
    obtain ⟨hry, hrz⟩ := hres_orth x y z hy hz hyz
    have hdiff : x - (s • y + t • z) =
        (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z) -
          ((s - (@Inner.inner ℝ E _ x y)) • y + (t - (@Inner.inner ℝ E _ x z)) • z) := by
      rw [sub_smul, sub_smul]
      abel
    have hr_cross : @Inner.inner ℝ E _
        (x - (@Inner.inner ℝ E _ x y) • y - (@Inner.inner ℝ E _ x z) • z)
        ((s - (@Inner.inner ℝ E _ x y)) • y + (t - (@Inner.inner ℝ E _ x z)) • z) = 0 := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hry, hrz]
      ring
    have hdist_sq : dist x (s • y + t • z) ^ 2 =
        dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ^ 2 +
          (s - (@Inner.inner ℝ E _ x y)) ^ 2 + (t - (@Inner.inner ℝ E _ x z)) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, hdiff, norm_sub_sq_real, hr_cross,
        hortho_sq y z hy hz hyz, sub_add_eq_sub_sub]
      ring
    have hdist_le :
        dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ≤
          dist x (s • y + t • z) := by
      have h0 : 0 ≤ dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) :=
        dist_nonneg
      have h1 : 0 ≤ dist x (s • y + t • z) := dist_nonneg
      have hsq :
          dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) ^ 2 ≤
            dist x (s • y + t • z) ^ 2 := by
        nlinarith [hdist_sq, sq_nonneg (s - (@Inner.inner ℝ E _ x y)),
          sq_nonneg (t - (@Inner.inner ℝ E _ x z))]
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : (0 : ℝ) <
        dist x ((@Inner.inner ℝ E _ x y) • y + (@Inner.inner ℝ E _ x z) • z) +
          dist x (s • y + t • z))]
    refine ⟨hdist_sq, hdist_le, ?_, ?_⟩
    · rw [hd, hd]
      exact hdist_le
    · rw [Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd,
        Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right hdist_le (Real.log_nonneg (by norm_num))
  · intro E _ _ p hd x y z hy hz hyz
    obtain ⟨hur, hpyth⟩ := hpyth_all x y z hy hz hyz
    refine ⟨?_, hortho_sq y z hy hz hyz _ _, hur, ?_⟩
    · rw [dist_eq_norm, sub_add_eq_sub_sub]
      linarith [hpyth]
    · rw [hd, dist_eq_norm, sub_add_eq_sub_sub]
      linarith [hpyth]
