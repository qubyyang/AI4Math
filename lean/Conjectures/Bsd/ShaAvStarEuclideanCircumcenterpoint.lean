import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanCircumcenterpoint : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a b c u : ℝ) (q r : E), u = s * (s - 17 * a) + 15 * b ^ 2 + 11 * c ^ 2 → dist q r = u → u - 11 * c ^ 2 = s * (s - 17 * a) + 15 * b ^ 2 ∧ u = s ^ 2 - 17 * s * a + 15 * b ^ 2 + 11 * c ^ 2 ∧ p.d q r = s * (s - 17 * a) + 15 * b ^ 2 + 11 * c ^ 2)) := by
  intro E _ _ p hd s a b c u q r hu hdist
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · rw [hu]; ring
  · rw [hd, hdist, hu]
