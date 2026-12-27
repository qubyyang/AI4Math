import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanPoncelet : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (R t u : ℝ) (q r : E), u = 2 * R - t → dist q r = u → 2 * u = 4 * R - 2 * t ∧ u + t = 2 * R ∧ p.d q r = 2 * R - t)) := by
  intro E _ _ p hd R t u q r hu hdist
  refine ⟨?_, ?_, (hd q r).trans (hdist.trans hu)⟩
  · linarith only [hu]
  · linarith only [hu]
