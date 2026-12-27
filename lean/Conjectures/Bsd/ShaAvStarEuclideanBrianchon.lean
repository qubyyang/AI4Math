import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanBrianchon : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d e f : ℝ) (q r : E), a + c + e = b + d + f → dist q r = (a + b + c + d + e + f) / 2 → (a + b + c + d + e + f) / 2 = a + c + e ∧ (a + b + c + d + e + f) / 2 = b + d + f ∧ p.d q r = a + c + e)) := by
  intro E _ _ p hp a b c d e f q r hbalance hdist
  have hhalf : (a + b + c + d + e + f) / 2 = a + c + e := by
    linarith only [hbalance]
  exact ⟨hhalf, hhalf.trans hbalance, (hp q r).trans (hdist.trans hhalf)⟩
