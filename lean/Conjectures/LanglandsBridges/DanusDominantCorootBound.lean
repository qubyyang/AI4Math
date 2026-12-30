import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul

theorem Conjectures.LanglandsBridges.DanusDominantCorootBound : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (A : Matrix I I ℚ)
      (w x ρ : I → ℚ) (g : ℕ),
      (∀ i j, i ≠ j → A i j ≤ 0) → (∀ i, 0 < w i) → (∀ i, 0 < A.mulVec w i) →
      (∀ i, A.mulVec ρ i = 1) →
      (∀ i, A.mulVec x i ≤ 2*(g:ℚ)-2) →
      ∀ i, x i ≤ (2*(g:ℚ)-2) * ρ i) := by
  classical
  intro I _ A w x ρ g hA hw hAw hρ hx i
  let c : ℚ := 2 * (g : ℚ) - 2
  let y : I → ℚ := x - c • ρ
  have hy (j : I) : A.mulVec y j ≤ 0 := by
    change A.mulVec (x - c • ρ) j ≤ 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    change A.mulVec x j - c * A.mulVec ρ j ≤ 0
    rw [hρ j, mul_one]
    exact sub_nonpos.mpr (hx j)
  change x i ≤ c * ρ i
  apply le_of_not_gt
  intro hi
  have hiPos : 0 < y i := by
    change 0 < x i - c * ρ i
    exact sub_pos.mpr hi
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun j => y j / w j) ⟨i, Finset.mem_univ i⟩
  let t : ℚ := y k / w k
  have ht : 0 < t := lt_of_lt_of_le (div_pos hiPos (hw i)) (hk i (Finset.mem_univ i))
  have hle (j : I) : y j ≤ t * w j :=
    (div_le_iff₀ (hw j)).mp (hk j (Finset.mem_univ j))
  have heq : t * w k = y k := div_mul_cancel₀ (y k) (ne_of_gt (hw k))
  have hrow : t * A.mulVec w k ≤ A.mulVec y k := by
    simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      t * (A k j * w j) = A k j * (t * w j) := mul_left_comm t (A k j) (w j)
      _ ≤ A k j * y j := by
        by_cases hj : j = k
        · subst j
          exact le_of_eq (congrArg (fun q : ℚ => A k k * q) heq)
        · exact mul_le_mul_of_nonpos_left (hle j) (hA k j (fun hkj => hj (Eq.symm hkj)))
  exact (not_lt_of_ge (hy k)) (lt_of_lt_of_le (mul_pos ht (hAw k)) hrow)
