import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.Cond2SubsetVariance : (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n k : ℕ) (x : Fin n → E), k ≤ n →
  ((n : ℝ) - 1) * (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ‖(n : ℝ) • (∑ i ∈ s, x i) - (k : ℝ) • (∑ i, x i)‖ ^ 2) =
  (Nat.choose n k : ℝ) * k * ((n : ℝ) - k) *
    ((n : ℝ) * (∑ i, ‖x i‖ ^ 2) - ‖∑ i, x i‖ ^ 2)) := by
  intro E _ _ n k x _hk
  classical
  let P := (univ : Finset (Fin n)).powersetCard k
  let c (d : ℕ) : ℝ := if d ≤ k then (Nat.choose (n - d) (k - d) : ℝ) else 0
  have count (t : Finset (Fin n)) :
      ((P.filter (t ⊆ ·)).card : ℝ) = c t.card := by
    by_cases ht : t.card ≤ k
    · simp only [c, ite_eq_left ht, P, card_filter_powersetCard_subset t univ k
        (subset_univ t) ht, card_univ, Fintype.card_fin]
    · have he : P.filter (t ⊆ ·) = ∅ := by
        refine filter_eq_empty_iff.mpr ?_
        intro s hs hts
        exact ht ((card_le_card hts).trans_eq (mem_powersetCard.mp hs).2)
      simp [he, c, ht]
  have pairs (f : Fin n → Fin n → ℝ) :
      (∑ s ∈ P, ∑ i ∈ s, ∑ j ∈ s, f i j) =
        c 2 * (∑ i, ∑ j, f i j) + (c 1 - c 2) * ∑ i, f i i := by
    calc
      _ = ∑ i, ∑ s ∈ P.filter (fun s => i ∈ s), ∑ j ∈ s, f i j := by
        exact sum_comm' (s := P) (t := fun s => s) (t' := univ)
          (s' := fun i => P.filter (fun s => i ∈ s))
          (f := fun s i => ∑ j ∈ s, f i j) (by intros; simp)
      _ = ∑ i, ∑ j, ∑ s ∈ P.filter (fun s => ({i, j} : Finset (Fin n)) ⊆ s),
            f i j := by
        refine sum_congr rfl fun i _ => ?_
        exact sum_comm' (s := P.filter (fun s => i ∈ s)) (t := fun s => s)
          (t' := univ) (s' := fun j => P.filter (fun s => ({i, j} : Finset (Fin n)) ⊆ s))
          (f := fun _ j => f i j) (by intros; simp [insert_subset_iff, and_assoc])
      _ = ∑ i, ∑ j, (c 2 * f i j + if i = j then (c 1 - c 2) * f i i else 0) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sum_const, nsmul_eq_mul, count]
        by_cases hij : i = j
        · subst j
          simp only [insert_eq_of_mem (mem_singleton_self i), card_singleton, ite_true]
          ring
        · rw [card_pair_eq_two_iff.mpr hij, ite_eq_right hij, add_zero]
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  -- Evaluate the pair count on a matrix with zero row sums.
  let g (i j : Fin n) : ℝ := (if i = j then (n : ℝ) else 0) - 1
  have test (s : Finset (Fin n)) :
      (∑ i ∈ s, ∑ j ∈ s, g i j) = (s.card : ℝ) * ((n : ℝ) - s.card) := by
    calc
      _ = ∑ _i ∈ s, ((n : ℝ) - s.card) := by
        refine sum_congr rfl fun i hi => ?_
        simp [g, sum_sub_distrib, hi, nsmul_eq_mul]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have coeff : (Nat.choose n k : ℝ) * k * ((n : ℝ) - k) =
      (c 1 - c 2) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    calc
      _ = ∑ s ∈ P, ((k : ℝ) * ((n : ℝ) - k)) := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
        simp [P]
      _ = ∑ s ∈ P, ∑ i ∈ s, ∑ j ∈ s, g i j := by
        refine sum_congr rfl fun s hs => ?_
        rw [test, (mem_powersetCard.mp hs).2]
      _ = _ := by
        rw [pairs, test]
        simp [g, nsmul_eq_mul]
        left
        ring
  let y (i : Fin n) := (n : ℝ) • x i - ∑ j, x j
  have centered (s : Finset (Fin n)) :
      (∑ i ∈ s, y i) = (n : ℝ) • (∑ i ∈ s, x i) - (s.card : ℝ) • (∑ j, x j) := by
    simp only [y, sum_sub_distrib, ← smul_sum, sum_const, Nat.cast_smul_eq_nsmul]
  have hy : ∑ i, y i = 0 := by
    rw [centered, card_univ, Fintype.card_fin, sub_self]
  have energy : (∑ i, ‖y i‖ ^ 2) =
      (n : ℝ) * ((n : ℝ) * (∑ i, ‖x i‖ ^ 2) - ‖∑ i, x i‖ ^ 2) := by
    simp only [y, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n),
      real_inner_smul_left, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [← sum_inner, real_inner_self_eq_norm_sq, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have gram (s : Finset (Fin n)) :
      (∑ i ∈ s, ∑ j ∈ s, inner ℝ (y i) (y j)) = ‖∑ i ∈ s, y i‖ ^ 2 := by
    simp only [← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  have total :
      (∑ s ∈ P, ‖(n : ℝ) • (∑ i ∈ s, x i) - (k : ℝ) • (∑ i, x i)‖ ^ 2) =
        (c 1 - c 2) * ∑ i, ‖y i‖ ^ 2 := by
    calc
      _ = ∑ s ∈ P, ∑ i ∈ s, ∑ j ∈ s, inner ℝ (y i) (y j) := by
        refine sum_congr rfl fun s hs => ?_
        rw [gram, centered, (mem_powersetCard.mp hs).2]
      _ = _ := by
        rw [pairs, gram, hy]
        simp
  rw [total, energy, coeff]
  ring
