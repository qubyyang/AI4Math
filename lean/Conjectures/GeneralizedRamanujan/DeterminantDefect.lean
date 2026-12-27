import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-- The determinant-defect step in C3 (generic temperedness) of the manuscript:
if one factor has norm strictly below one and every other factor has norm at
most one, the product has norm strictly below one. -/
theorem Conjectures.GeneralizedRamanujan.DeterminantDefect : (by
  classical
  exact ∀ (I : Type) [Fintype I] (a : I → ℂ), (∀ i, ‖a i‖ ≤ 1) → (∃ i, ‖a i‖ < 1) → ‖∏ i, a i‖ < 1) := by
  classical
  intro I inst a ha hstrict
  obtain ⟨i, hi⟩ := hstrict
  have hrest : (∏ j ∈ (Finset.univ : Finset I).erase i, ‖a j‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg (a j)) (fun j _ => ha j)
  calc
    ‖∏ j, a j‖ = ∏ j, ‖a j‖ := Complex.norm_prod Finset.univ a
    _ = ‖a i‖ * ∏ j ∈ (Finset.univ : Finset I).erase i, ‖a j‖ :=
      (Finset.mul_prod_erase Finset.univ (fun j => ‖a j‖) (Finset.mem_univ i)).symm
    _ ≤ ‖a i‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg (a i))
    _ < 1 := by simpa only [mul_one] using hi
