import Mathlib.Algebra.CharZero.Defs
import Mathlib.Basic.ExistsUnique
import Mathlib.LinearAlgebra.Matrix.Block

theorem Conjectures.LanglandsBridges.DanusLogarithmicGaugeElimination : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (m n : ℕ)
      (d : Fin m → ℕ) (B : Matrix (Fin m) (Fin m) k) (x : Fin m → k),
      (∀ i j, j ≤ i → B i j = 0) →
      let y := fun (q : Fin m → k) (i : Fin m) =>
        x i + B.mulVec q i + ((d i : k) - n) * q i
      ∃! q : Fin m → k, (∀ i, d i ≤ n → q i = 0) ∧
        (∀ i, n < d i → y q i = 0)) := by
  classical
  intro k _ _ m n d B x hB
  let w : Fin m → k := fun i => (d i : k) - (n : k)
  let C := B + Matrix.diagonal w
  let A : Matrix (Fin m) (Fin m) k := Matrix.of fun i j =>
    if d i ≤ n then (1 : Matrix (Fin m) (Fin m) k) i j else C i j
  let b : Fin m → k := fun i => if d i ≤ n then 0 else -x i
  have hA : A.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    by_cases hi : d i ≤ n
    · simp only [A, Matrix.of_apply, if_pos hi, Matrix.one_apply_ne (ne_of_gt hij)]
    · simp only [A, Matrix.of_apply, if_neg hi, C, Matrix.add_apply, hB i j hij.le,
        Matrix.diagonal_apply_ne _ (ne_of_gt hij), add_zero]
  have hdet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    apply (Matrix.IsUpperTriangular.det_ne_zero_iff hA).mpr
    intro i
    change A i i ≠ 0
    by_cases hi : d i ≤ n
    · simpa only [A, Matrix.of_apply, if_pos hi, Matrix.one_apply_eq] using
        (one_ne_zero : (1 : k) ≠ 0)
    · simp only [A, Matrix.of_apply, if_neg hi, C, Matrix.add_apply, hB i i le_rfl,
        Matrix.diagonal_apply_eq, zero_add, w]
      exact sub_ne_zero.mpr (fun h => hi (le_of_eq ((Nat.cast_inj (R := k)).mp h)))
  have hlow (q : Fin m → k) (i : Fin m) (hi : d i ≤ n) : A.mulVec q i = q i := by
    calc
      A.mulVec q i = (1 : Matrix (Fin m) (Fin m) k).mulVec q i := by
        simp only [Matrix.mulVec_apply_eq_sum, A, Matrix.of_apply, if_pos hi]
      _ = q i := by rw [Matrix.one_mulVec]
  have hhigh (q : Fin m → k) (i : Fin m) (hi : ¬ d i ≤ n) :
      A.mulVec q i = B.mulVec q i + w i * q i := by
    calc
      A.mulVec q i = C.mulVec q i := by
        simp only [Matrix.mulVec_apply_eq_sum, A, Matrix.of_apply, if_neg hi]
      _ = B.mulVec q i + w i * q i := by
        simp only [C, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  have hiff (q : Fin m → k) : A.mulVec q = b ↔
      (∀ i, d i ≤ n → q i = 0) ∧
      (∀ i, n < d i → x i + B.mulVec q i + w i * q i = 0) := by
    constructor
    · intro h
      constructor
      · intro i hi
        simpa only [hlow q i hi, b, if_pos hi] using congrFun h i
      · intro i hi
        have hn : ¬ d i ≤ n := not_le.mpr hi
        have he : B.mulVec q i + w i * q i = -x i := by
          simpa only [hhigh q i hn, b, if_neg hn] using congrFun h i
        rw [add_assoc, he, add_neg_cancel]
    · intro h
      funext i
      by_cases hi : d i ≤ n
      · simpa only [hlow q i hi, b, if_pos hi] using h.1 i hi
      · have hz := h.2 i (lt_of_not_ge hi)
        rw [add_assoc] at hz
        simpa only [hhigh q i hi, b, if_neg hi] using eq_neg_of_add_eq_zero_right hz
  refine ⟨(A⁻¹).mulVec b, (hiff _).mp ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  · intro q hq
    have he := (hiff q).mpr hq
    calc
      q = (A⁻¹).mulVec (A.mulVec q) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      _ = (A⁻¹).mulVec b := by rw [he]
