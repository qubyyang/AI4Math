import Mathlib

-- Counterexample to the endpoint estimate from the exceptional descent manuscript.
-- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/01-exceptional-descent/paper.md
theorem Conjectures.Cuts.Refute1ae7de938d8943b77b773b2a : ¬ (by
  classical
  exact ∀ a b x y z d : ℝ, a < 3/2 → 3/2 < b → 0 < d → x+y+z ≤ -d → a*y+(3-a)*z ≤ -d → b*y+(3-b)*z ≤ -d → x+3*y+3*z ≤ -7*d) := by
  intro h
  have hbad := h 1 2 (-1) (-1) (-1) 3
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hbad
