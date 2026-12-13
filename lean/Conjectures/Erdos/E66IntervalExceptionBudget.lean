import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

theorem Conjectures.Erdos.E66IntervalExceptionBudget : (by
  classical
  exact ∀ (Q L R T : ℕ) (d η V : ℝ) (A : Fin Q → ℕ → ℝ),
    0 < T → L ≤ R * T → 0 ≤ d → 0 < η → 0 ≤ V →
    (∀ u, Monotone (A u)) →
    (∀ k : ℕ, k ≤ L → (∑ u : Fin Q, (A u k - d * (k : ℝ)) ^ 2) ≤ V) →
    ∃ B : Finset (Fin Q),
      (B.card : ℝ) * η ^ 2 ≤ ((R : ℝ) + 1) * V ∧
      ∀ u : Fin Q, u ∉ B → ∀ a b : ℕ, a ≤ b → b ≤ L →
        |(A u b - A u a) - d * ((b : ℝ) - (a : ℝ))| ≤
          2 * (η + d * (T : ℝ))) := by
  classical
  intro Q L R T d η V A hT hL hd hη _hV hmono hvariance
  let grid (r : ℕ) := min (r * T) L
  let bad (r : ℕ) : Finset (Fin Q) :=
    Finset.univ.filter (fun u => η < |A u (grid r) - d * (grid r : ℝ)|)
  let B := (Finset.range (R + 1)).biUnion bad
  have grid_le (r : ℕ) : grid r ≤ L := min_le_right _ _
  have bad_budget (r : ℕ) : ((bad r).card : ℝ) * η ^ 2 ≤ V := by
    calc
      ((bad r).card : ℝ) * η ^ 2 = ∑ u ∈ bad r, η ^ 2 := by simp
      _ ≤ ∑ u ∈ bad r, (A u (grid r) - d * (grid r : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hexcess : η < |A u (grid r) - d * (grid r : ℝ)| :=
          (Finset.mem_filter.mp hu).2
        rw [← sq_abs (A u (grid r) - d * (grid r : ℝ))]
        exact (sq_le_sq₀ hη.le (abs_nonneg _)).2 hexcess.le
      _ ≤ ∑ u : Fin Q, (A u (grid r) - d * (grid r : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => sq_nonneg _
      _ ≤ V := hvariance (grid r) (grid_le r)
  refine ⟨B, ?_, ?_⟩
  · have hcard : (B.card : ℝ) ≤ (∑ r ∈ Finset.range (R + 1), (bad r).card : ℕ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.range (R + 1)) (t := bad))
    calc
      (B.card : ℝ) * η ^ 2 ≤
          (∑ r ∈ Finset.range (R + 1), ((bad r).card : ℝ)) * η ^ 2 := by
        push_cast at hcard
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ∑ r ∈ Finset.range (R + 1), ((bad r).card : ℝ) * η ^ 2 := by
        rw [Finset.sum_mul]
      _ ≤ ∑ r ∈ Finset.range (R + 1), V := Finset.sum_le_sum fun r _ => bad_budget r
      _ = ((R : ℝ) + 1) * V := by simp
  · intro u hu a b hab hb
    have grid_error (r : ℕ) (hr : r ≤ R) :
        |A u (grid r) - d * (grid r : ℝ)| ≤ η := by
      apply le_of_not_gt
      intro hexcess
      apply hu
      exact Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexcess⟩⟩
    -- Bound the error at each index using adjacent grid points.
    have point_error (n : ℕ) (hn : n ≤ L) :
        |A u n - d * (n : ℝ)| ≤ η + d * (T : ℝ) := by
      rcases hn.eq_or_lt with heq | hnlt
      · have hlast : grid R = L := min_eq_right hL
        rw [heq]
        simpa only [hlast] using (grid_error R le_rfl).trans
          (le_add_of_nonneg_right (mul_nonneg hd (Nat.cast_nonneg T)))
      · let r := n / T
        have hlow : r * T ≤ n := Nat.div_mul_le_self n T
        have hupp : n < (r + 1) * T := by
          exact (Nat.div_lt_iff_lt_mul hT).mp (Nat.lt_succ_self r)
        have hr : r < R := by
          exact (Nat.div_lt_iff_lt_mul hT).mpr (hnlt.trans_le hL)
        have hgridlow : grid r = r * T := min_eq_left (hlow.trans hn)
        have hleft : grid r ≤ n := by simpa only [hgridlow] using hlow
        have hright : n ≤ grid (r + 1) := le_min hupp.le hn
        have hleftWidth : n ≤ grid r + T := by
          rw [hgridlow]
          simpa only [Nat.add_mul, Nat.one_mul] using hupp.le
        have hrightWidth : grid (r + 1) ≤ n + T := by
          apply (min_le_left ((r + 1) * T) L).trans
          simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add_right hlow T
        have hleftReal : (n : ℝ) ≤ (grid r : ℝ) + (T : ℝ) := by exact_mod_cast hleftWidth
        have hrightReal : (grid (r + 1) : ℝ) ≤ (n : ℝ) + (T : ℝ) := by
          exact_mod_cast hrightWidth
        have hleftDensity := mul_le_mul_of_nonneg_left hleftReal hd
        have hrightDensity := mul_le_mul_of_nonneg_left hrightReal hd
        rw [mul_add] at hleftDensity hrightDensity
        have hlo := (abs_le.mp (grid_error r hr.le)).1
        have hhi := (abs_le.mp (grid_error (r + 1) (Nat.succ_le_of_lt hr))).2
        apply abs_le.mpr
        constructor
        · linarith [hmono u hleft]
        · linarith [hmono u hright]
    have haError := abs_le.mp (point_error a (hab.trans hb))
    have hbError := abs_le.mp (point_error b hb)
    rw [mul_sub]
    exact abs_le.mpr ⟨by linarith [haError.2, hbError.1], by linarith [haError.1, hbError.2]⟩
