import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreTraceBilinearSavingToShiftedApCancellation : (letI := Classical.propDecidable;
∀ (J : Finset ℕ) (B : ℕ → ℂ) (X q δ C : ℝ),
  16 ≤ X → 2 ≤ q → 0 < δ → 0 ≤ C →
  (J.card : ℝ) ≤ (Real.log X) ^ 2 →
  (∀ j ∈ J, ‖B j‖ ≤ C * X * (q ^ (-δ))) →
  ‖∑ j ∈ J, B j‖ ≤ C * X * ((Real.log X) ^ 2) * (q ^ (-δ))) := by
  intro J B X q δ C hX hq _hδ hC hJ hB
  have hnn : 0 ≤ C * X * (q ^ (-δ)) := by positivity
  calc ‖∑ j ∈ J, B j‖
      ≤ ∑ j ∈ J, ‖B j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, (C * X * (q ^ (-δ))) := Finset.sum_le_sum fun j hj => hB j hj
    _ = (J.card : ℝ) * (C * X * (q ^ (-δ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Real.log X) ^ 2) * (C * X * (q ^ (-δ))) :=
        mul_le_mul_of_nonneg_right hJ hnn
    _ = C * X * ((Real.log X) ^ 2) * (q ^ (-δ)) := by ring
