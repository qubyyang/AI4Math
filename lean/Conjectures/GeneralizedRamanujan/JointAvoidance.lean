import Mathlib

open Filter

/-- The joint avoidance step in C3 (generic temperedness): each translated
affine constraint excludes at most one natural number. Two finite intersections
give a common tail on which all constraints hold.

https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L272
-/
theorem Conjectures.GeneralizedRamanujan.JointAvoidance : (by
  classical
  exact ∀ (I J : Type) [Fintype I] [Fintype J] (a : I → ℝ) (b : I → J → ℝ), (∀ i, a i ≠ 0) → ∃ N : ℕ, ∀ n ≥ N, ∀ i j, a i*(n:ℝ)+b i j ≠ 0) := by
  classical
  intro I J _ _ a b ha
  apply Filter.eventually_atTop.mp
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hroot : ∃ m : ℕ, a i * (m : ℝ) + b i j = 0
  · obtain ⟨m, hm⟩ := hroot
    refine (Filter.eventually_gt_atTop m).mono ?_
    intro n hmn hn
    have hcast : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    have hdiff : a i * ((n : ℝ) - (m : ℝ)) = 0 := calc
      _ = (a i * (n : ℝ) + b i j) - (a i * (m : ℝ) + b i j) := by ring
      _ = 0 := by simp [hn, hm]
    exact (mul_ne_zero (ha i) (ne_of_gt (sub_pos.mpr hcast))) hdiff
  · exact Filter.Eventually.of_forall fun n hn => hroot ⟨n, hn⟩
