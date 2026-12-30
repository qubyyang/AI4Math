import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

theorem Conjectures.LanglandsBridges.DanusWildBlockTrace : (by
  classical
  exact
    ∀ (J I : Type) [Group J] [Fintype J] [Fintype I] [MulAction J I]
      (n : ℕ) (T : J → I → Matrix (Fin n) (Fin n) ℂ),
      let B := fun g : J => Matrix.of (fun x y : I × Fin n =>
        if x.1 = g • y.1 then T g y.1 x.2 y.2 else 0)
      let P := fun g : J => Matrix.of (fun i j : I => if i = g • j then (1 : ℂ) else 0)
      let S := fun i : I => Finset.univ.filter (fun g : J => g • i = i)
      let avg := fun (A : Finset J) (χ : J → ℂ) => (∑ g ∈ A, χ g) / (A.card : ℂ)
      (n : ℂ) * avg Finset.univ (fun g => Matrix.trace (P g)) -
        avg Finset.univ (fun g => Matrix.trace (B g)) =
      ∑ i : I, ((S i).card : ℂ) / Fintype.card J *
        ((n : ℂ) - avg (S i) (fun g => Matrix.trace (T g i)))) := by
  classical
  intro J I _ _ _ _ n T B P S avg
  have hP (g : J) :
      Matrix.trace (P g) = ∑ i : I, if g • i = i then (1 : ℂ) else 0 := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g • i = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hB (g : J) :
      Matrix.trace (B g) = ∑ i : I, if g • i = i then Matrix.trace (T g i) else 0 := by
    simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g • i = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hsum (χ : J → I → ℂ) :
      (∑ g : J, ∑ i : I, if g • i = i then χ g i else 0) =
        ∑ i : I, ∑ g ∈ S i, χ g i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_filter (s := Finset.univ)
      (fun g : J => g • i = i) (fun g => χ g i)).symm
  have hPsum :
      (∑ g : J, Matrix.trace (P g)) = ∑ i : I, ((S i).card : ℂ) := by
    simp only [hP]
    rw [hsum (fun _ _ => (1 : ℂ))]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hBsum :
      (∑ g : J, Matrix.trace (B g)) = ∑ i : I, ∑ g ∈ S i, Matrix.trace (T g i) := by
    simp only [hB]
    exact hsum (fun g i => Matrix.trace (T g i))
  have hcard (i : I) : ((S i).card : ℂ) ≠ 0 := by
    have h : (S i).Nonempty := ⟨1, by simp [S, one_smul]⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr h)
  simp only [avg, Finset.card_univ, hPsum, hBsum]
  rw [← mul_div_assoc, Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (n : ℂ) ((S i).card : ℂ), ← mul_div_right_comm,
    mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ (hcard i)]
