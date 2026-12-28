import Mathlib

theorem Conjectures.Goldbach.Gn25AdaptiveSecondOrderBalanceCertificate : (∀ (u v w : ℕ), u < v → v < w → v = 3 * u → w = 2 * v → u % 7 = 0 → w - u = 245 → u + v + w = 490 → Even w → Odd v → u < v ∧ v < w ∧ v = 3 * u ∧ w = 2 * v ∧ u % 7 = 0 ∧ w - u = 245 ∧ u + v + w = 490 ∧ Even w ∧ Odd v) := by
  intro u v w h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
