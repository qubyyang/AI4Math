import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases

/-- The root-generation step in C3 (generic temperedness) of
*Function-Field Ramanujan and Reciprocity*, §4, line 336 of revision
`9eae387a1d9a97f76bf88f0f92381f17e39277b2`.
The intertwining identity on the two root subgroups extends to all of
`SL(2, ℂ)` by transvection induction and closure under multiplication. -/
theorem Conjectures.GeneralizedRamanujan.DeligneRootGeneration : (by
  classical
  exact ∀ (H : Type) [Group H] (f g : Matrix.SpecialLinearGroup (Fin 2) ℂ →* H) (a : H), (∀ t : ℂ, a * f (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t : Matrix.SpecialLinearGroup (Fin 2) ℂ) = g (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t : Matrix.SpecialLinearGroup (Fin 2) ℂ) * a) → (∀ t : ℂ, a * f (Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero t : Matrix.SpecialLinearGroup (Fin 2) ℂ) = g (Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero t : Matrix.SpecialLinearGroup (Fin 2) ℂ) * a) → ∀ s, a * f s = g s * a) := by
  intro H _ f g a upper lower s
  refine Matrix.SL2.transvection_induction (fun x => a * f x = g x * a) ?_ ?_ s
  · intro i j hij t
    fin_cases i <;> fin_cases j <;>
      first
      | exact upper t
      | exact lower t
      | exact (hij rfl).elim
  · intro x y hx hy
    calc
      a * f (x * y) = (a * f x) * f y := by rw [map_mul, mul_assoc]
      _ = g x * (a * f y) := by rw [hx, mul_assoc]
      _ = g (x * y) * a := by rw [hy, map_mul, mul_assoc]
