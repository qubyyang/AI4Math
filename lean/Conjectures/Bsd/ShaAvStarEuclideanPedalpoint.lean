import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanPedalpoint : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t u : ℝ) (q r : E), u = (18 * R + 11 * t) ^ 2 → dist q r = u → u - 324 * R ^ 2 = 396 * R * t + 121 * t ^ 2 ∧ u = 324 * R ^ 2 + 11 * t * (36 * R + 11 * t) ∧ p.d q r = (18 * R + 11 * t) ^ 2)) := by
  intro E _ _ p hp R t u q r hu hqr
  exact ⟨by rw [hu]; ring, by rw [hu]; ring, by rw [hp, hqr, hu]⟩
