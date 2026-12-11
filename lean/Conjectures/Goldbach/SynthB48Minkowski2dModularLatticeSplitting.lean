import Mathlib.Analysis.Real.Sqrt

theorem Conjectures.Goldbach.SynthB48Minkowski2dModularLatticeSplitting : (letI := Classical.propDecidable;
∀ (q : ℕ) (U V eps : ℝ),
  1 ≤ q → 0 < U → 0 < V → 0 < eps →
  ((4 * U * V > 4 * (q : ℝ)) ↔ (U * V > (q : ℝ))) ∧
  (4 * (Real.sqrt (q : ℝ) + eps) * (Real.sqrt (q : ℝ) + eps) > 4 * (q : ℝ)) ∧
  ((U * V > (q : ℝ)) → 2 * Real.sqrt (q : ℝ) < U + V)) := by
  intro q U V eps _ hU hV heps
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hs := Real.sqrt_nonneg (q : ℝ)
  have hsq := Real.sq_sqrt hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    nlinarith only [h]
  · intro h
    nlinarith only [h]
  · nlinarith only [hsq, sq_pos_of_pos heps, mul_nonneg hs heps.le]
  · intro hUV
    have hsum : 0 < (U + V) / 2 := half_pos (add_pos hU hV)
    have hroot : Real.sqrt (q : ℝ) < (U + V) / 2 :=
      (Real.sqrt_lt hq hsum.le).2 (by nlinarith only [hUV, sq_nonneg (U - V)])
    linarith only [hroot]
