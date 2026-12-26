import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanStewartSegment : (((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E) (t : ℝ), dist a ((1 - t) • b + t • c) ^ 2 = (1 - t) * dist a b ^ 2 + t * dist a c ^ 2 - t * (1 - t) * dist b c ^ 2 ∧ p.d a ((1 - t) • b + t • c) ^ 2 = (1 - t) * dist a b ^ 2 + t * dist a c ^ 2 - t * (1 - t) * dist b c ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (b c : E) (t : ℝ), dist b ((1 - t) • b + t • c) = |t| * dist b c ∧ dist c ((1 - t) • b + t • c) = |1 - t| * dist b c ∧ dist b ((1 - t) • b + t • c) ^ 2 = t ^ 2 * dist b c ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), dist a ((1 - (2 : ℝ)⁻¹) • b + (2 : ℝ)⁻¹ • c) ^ 2 = (2 * dist a b ^ 2 + 2 * dist a c ^ 2 - dist b c ^ 2) / 4 ∧ dist a ((1 - (0 : ℝ)) • b + (0 : ℝ) • c) = dist a b ∧ dist a ((1 - (1 : ℝ)) • b + (1 : ℝ) • c) = dist a c))) := by
  have stewart {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (a b c : E) (t : ℝ) :
      dist a ((1 - t) • b + t • c) ^ 2 =
        (1 - t) * dist a b ^ 2 + t * dist a c ^ 2 - t * (1 - t) * dist b c ^ 2 := by
    have hpoint : ((1 - t) • b + t • c) - a = (1 - t) • (b - a) + t • (c - a) := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hbc : c - b = (c - a) - (b - a) := by abel
    simp only [dist_eq_norm']
    rw [hpoint, hbc, norm_add_sq_real, norm_sub_sq_real (c - a) (b - a)]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm (b - a) (c - a)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hp a b c t
    exact ⟨stewart a b c t, by simpa only [hp] using stewart a b c t⟩
  · intro E _ _ _ _ b c t
    have hb : dist b ((1 - t) • b + t • c) = |t| * dist b c := by
      simpa only [AffineMap.lineMap_apply_module, Real.norm_eq_abs] using
        (dist_left_lineMap b c t)
    have hc : dist c ((1 - t) • b + t • c) = |1 - t| * dist b c := by
      simpa only [AffineMap.lineMap_apply_module, Real.norm_eq_abs] using
        (dist_right_lineMap b c t)
    exact ⟨hb, hc, by rw [hb, mul_pow, sq_abs]⟩
  · intro E _ _ _ _ a b c
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ = (1 - (2 : ℝ)⁻¹) * dist a b ^ 2 + (2 : ℝ)⁻¹ * dist a c ^ 2 -
            (2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹) * dist b c ^ 2 := stewart a b c _
        _ = _ := by norm_num <;> ring
    · simp
    · simp
