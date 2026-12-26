import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanVarignon : (((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), dist ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) = dist a c / 2 ∧ dist ((2 : ℝ)⁻¹ • (b + c)) ((2 : ℝ)⁻¹ • (c + d)) = dist b d / 2 ∧ dist ((2 : ℝ)⁻¹ • (c + d)) ((2 : ℝ)⁻¹ • (d + a)) = dist c a / 2 ∧ dist ((2 : ℝ)⁻¹ • (d + a)) ((2 : ℝ)⁻¹ • (a + b)) = dist d b / 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), dist ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) + dist ((2 : ℝ)⁻¹ • (b + c)) ((2 : ℝ)⁻¹ • (c + d)) + dist ((2 : ℝ)⁻¹ • (c + d)) ((2 : ℝ)⁻¹ • (d + a)) + dist ((2 : ℝ)⁻¹ • (d + a)) ((2 : ℝ)⁻¹ • (a + b)) = dist a c + dist b d ∧ p.d ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) = p.d a c / 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), ((2 : ℝ)⁻¹ • (((2 : ℝ)⁻¹ • (a + b)) + ((2 : ℝ)⁻¹ • (c + d)))) = ((2 : ℝ)⁻¹ • (((2 : ℝ)⁻¹ • (b + c)) + ((2 : ℝ)⁻¹ • (d + a)))) ∧ dist ((2 : ℝ)⁻¹ • (a + b)) ((4 : ℝ)⁻¹ • (a + b + c + d)) = dist ((2 : ℝ)⁻¹ • (c + d)) ((4 : ℝ)⁻¹ • (a + b + c + d)) ∧ dist ((2 : ℝ)⁻¹ • (b + c)) ((4 : ℝ)⁻¹ • (a + b + c + d)) = dist ((2 : ℝ)⁻¹ • (d + a)) ((4 : ℝ)⁻¹ • (a + b + c + d))))) := by
  have hside {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E) :
      dist ((2 : ℝ)⁻¹ • (x + y)) ((2 : ℝ)⁻¹ • (y + z)) = dist x z / 2 := by
    have hsub : (x + y) - (y + z) = x - z := by abel
    have hdist : dist (x + y) (y + z) = dist x z := by
      simpa only [dist_eq_norm, hsub]
    have hnorm : ‖(2 : ℝ)⁻¹‖ = (2 : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    rw [dist_smul₀, hdist, hnorm]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ _ a b c d
    exact ⟨hside a b c, hside b c d, hside c d a, hside d a b⟩
  · intro E _ _ p hp a b c d
    constructor
    · rw [hside a b c, hside b c d, hside c d a, hside d a b, dist_comm c a, dist_comm d b]
      ring
    · simpa only [hp] using hside a b c
  · intro E _ _ _ _ a b c d
    have hcenter (x y : E) :
        (2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) = (4 : ℝ)⁻¹ • (x + y) := by
      rw [← smul_add, smul_smul, show (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (4 : ℝ)⁻¹ by norm_num]
    have hequal (x y : E) :
        dist x ((2 : ℝ)⁻¹ • (x + y)) = dist y ((2 : ℝ)⁻¹ • (x + y)) := by
      simpa only [midpoint_eq_smul_add, invOf_eq_inv] using
        dist_left_midpoint_eq_dist_right_midpoint (𝕜 := ℝ) (V := E) x y
    have hac :
        (2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • (a + b) + (2 : ℝ)⁻¹ • (c + d)) =
          (4 : ℝ)⁻¹ • (a + b + c + d) := by
      rw [hcenter (a + b) (c + d)]
      congr 1
      abel
    have hbd :
        (2 : ℝ)⁻¹ • ((2 : ℝ)⁻¹ • (b + c) + (2 : ℝ)⁻¹ • (d + a)) =
          (4 : ℝ)⁻¹ • (a + b + c + d) := by
      rw [hcenter (b + c) (d + a)]
      congr 1
      abel
    refine ⟨hac.trans hbd.symm, ?_, ?_⟩
    · rw [← hac]
      exact hequal _ _
    · rw [← hbd]
      exact hequal _ _
