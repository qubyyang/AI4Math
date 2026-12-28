import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsPtWitnessNe : (let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x); ∀ d j : ℕ, pt d j → j ≠ 0 ∧ ∃ r y : ℚ, r ≠ 0 ∧ y ≠ 0 ∧ (let x := (j : ℚ) * r ^ 2; y ^ 2 = x ^ 3 - (d : ℚ) ^ 2 * x)) := by
  dsimp only
  rintro d j ⟨r, y, hy, heq⟩
  refine ⟨?_, r, y, ?_, hy, heq⟩
  · rintro rfl
    simp at heq
    exact hy heq
  · rintro rfl
    simp at heq
    exact hy heq
