import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AtgGramCorrection : (by
  classical
  let l (n : ℕ) := Real.log n
  let Mat (k : ℕ) := Fin k → Fin k → ℝ
  let bounded {k} (M : Mat k) (b : ℝ) := ∀ x : Fin k → ℝ,
    ∑ i, (∑ j, M i j * x j)^2 ≤ b^2 * ∑ j, (x j)^2
  let gram {k} (M : Mat k) (i j : Fin k) := ∑ r, M r i * M r j
  let cap (n : ℕ) (s h : ℝ) :=
    let η := h^2 * l n ^ 3 / (n*s)
    s / (2*h*Real.sqrt (1-η))
  let Scond (n : ℕ) (s h : ℝ) := 40003 ≤ n ∧ 0 < s ∧ 0 < h ∧
    4*h^2*l n^3 ≤ n*s
  let symm {k} (M : Mat k) := ∀ i j, M i j = M j i
  exact ∀ (k n : ℕ) (s h : ℝ) (M : Mat k) (w : Fin k → ℝ) (r : ℕ) (Z : Fin r → Fin k → ℝ), Scond n s h → symm M → (∀ i, 0 < w i) → (∀ i, ∑ j, |gram M i j + ∑ a, Z a i * Z a j| * w j ≤ cap n s h ^ 2 * w i) → bounded M (cap n s h)) := by
  classical
  dsimp only
  intro k n s h M w r Z _ _ hw hrow x
  let b := s / (2*h*Real.sqrt (1 - h^2 * (Real.log n)^3 / (n*s)))
  let A (i j : Fin k) := (∑ a, M a i * M a j) + ∑ a, Z a i * Z a j
  change ∀ i, ∑ j, |A i j| * w j ≤ b^2 * w i at hrow
  have hsym (i j : Fin k) : A i j = A j i := by
    unfold A
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have expand (m : ℕ) (P : Fin m → Fin k → ℝ) :
      (∑ i, ∑ j, (∑ a, P a i * P a j) * (x i * x j)) =
        ∑ a, (∑ i, P a i * x i)^2 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hform : (∑ i, ∑ j, A i j * (x i * x j)) =
      (∑ a, (∑ i, M a i * x i)^2) + ∑ a, (∑ i, Z a i * x i)^2 := by
    simp only [A, add_mul, Finset.sum_add_distrib, expand]
  let D (i j : Fin k) := |A i j| * w j * (x i ^ 2 / w i)
  have hpair (i j : Fin k) : 2 * (A i j * (x i * x j)) ≤ D i j + D j i := by
    have hi := hw i
    have hj := hw j
    have hy : 2 * (|x i| * |x j|) ≤
        w j * (x i ^ 2 / w i) + w i * (x j ^ 2 / w j) := by
      have hs := sq_nonneg (w j * |x i| - w i * |x j|)
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hs
      field_simp
      linarith only [hs]
    have hab := le_abs_self (A i j * (x i * x j))
    rw [abs_mul, abs_mul] at hab
    unfold D
    rw [hsym j i]
    linarith only [hab, mul_le_mul_of_nonneg_left hy (abs_nonneg (A i j))]
  have hD : (∑ i, ∑ j, D i j) ≤ b^2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hw i
    unfold D
    rw [← Finset.sum_mul]
    calc
      _ ≤ b^2 * w i * (x i ^ 2 / w i) :=
        mul_le_mul_of_nonneg_right (hrow i) (div_nonneg (sq_nonneg _) hi.le)
      _ = b^2 * x i ^ 2 := by field_simp
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at htotal
  have hswap : (∑ i, ∑ j, D j i) = ∑ i, ∑ j, D i j := Finset.sum_comm
  rw [hswap, hform] at htotal
  have hz : 0 ≤ ∑ a, (∑ i, Z a i * x i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ a, (∑ i, M a i * x i)^2) ≤ b^2 * ∑ i, x i ^ 2
  linarith only [htotal, hD, hz]
