import Mathlib.Algebra.QuadraticAlgebra.Basic

theorem Conjectures.Goldbach.AntParamQuadalgNormAddAndParallelogram : (by
  classical
  exact ∀ (a b : ℤ) (z w : QuadraticAlgebra ℤ a b),
    QuadraticAlgebra.norm (z + w) =
      QuadraticAlgebra.norm z + QuadraticAlgebra.norm w +
        2 * z.re * w.re + b * (z.re * w.im + z.im * w.re) - 2 * a * z.im * w.im ∧
    QuadraticAlgebra.norm (z + w) + QuadraticAlgebra.norm (z - w) =
      2 * (QuadraticAlgebra.norm z + QuadraticAlgebra.norm w)) := by
  intro a b z w
  refine Classical.byContradiction fun h => h ?_
  constructor <;>
    simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub] <;> ring
