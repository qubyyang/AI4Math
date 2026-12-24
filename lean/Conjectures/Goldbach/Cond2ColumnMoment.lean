import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

open scoped RealInnerProductSpace

theorem Conjectures.Goldbach.Cond2ColumnMoment : (∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ E) (T : E →ₗ[ℝ] F) (p : ℝ),
  0 < p → p ≤ 2 →
  ∑ j : Fin n, T.singularValues j.val ^ p ≤ ∑ i : Fin n, ‖T (e i)‖ ^ p) := by
  intro E F _ _ _ _ _ _ n e T p hp hp₂
  have hn : Module.finrank ℝ E = n :=
    (Module.finrank_eq_card_basis e.toBasis).trans (Fintype.card_fin n)
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let w (i j : Fin n) := ⟪e i, b j⟫ ^ 2
  have hrow (i : Fin n) : ∑ j, w i j = 1 := by
    unfold w
    rw [b.sum_sq_inner_left, e.norm_eq_one, one_pow]
  have hcol (j : Fin n) : ∑ i, w i j = 1 := by
    unfold w
    rw [e.sum_sq_inner_right, b.norm_eq_one, one_pow]
  have hev (j : Fin n) :
      (T.adjoint ∘ₗ T) (b j) = (T.singularValues j.val ^ 2) • b j := by
    rw [T.sq_singularValues_fin hn j]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn j
  have hdiag (i : Fin n) :
      ∑ j, w i j * T.singularValues j.val ^ 2 = ‖T (e i)‖ ^ 2 := by
    calc
      _ = ∑ j, ⟪e i, b j⟫ * ⟪b j, (T.adjoint ∘ₗ T) (e i)⟫ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold w
        rw [← T.isSymmetric_adjoint_comp_self (b j) (e i), hev j,
          real_inner_smul_left, real_inner_comm (e i) (b j)]
        ring
      _ = ‖T (e i)‖ ^ 2 := by
        rw [b.sum_inner_mul_inner, LinearMap.comp_apply, T.adjoint_inner_right,
          real_inner_self_eq_norm_sq]
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ (p / 2) = x ^ p := by
    rw [← Real.rpow_two x, ← Real.rpow_mul hx, show (2 : ℝ) * (p / 2) = p by ring]
  have hc := Real.concaveOn_rpow (show 0 ≤ p / 2 by linarith) (by linarith)
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, w i j * T.singularValues j.val ^ p := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hcol, one_mul]
    _ ≤ ∑ i : Fin n, ‖T (e i)‖ ^ p := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hj := hc.le_map_sum (w := w i) (p := fun j : Fin n => T.singularValues j.val ^ 2)
        (fun j _ => sq_nonneg _) (hrow i) (fun j _ => Set.mem_Ici.mpr (sq_nonneg _))
      simp only [smul_eq_mul, hdiag i] at hj
      rw [hpow _ (norm_nonneg _)] at hj
      simpa only [fun j : Fin n => hpow _ (T.singularValues_nonneg j.val)] using hj
