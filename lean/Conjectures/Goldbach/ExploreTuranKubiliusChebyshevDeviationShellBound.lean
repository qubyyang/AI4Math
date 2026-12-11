import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreTuranKubiliusChebyshevDeviationShellBound : (letI := Classical.propDecidable;
∀ (A : Finset ℕ) (f : ℕ → ℝ) (μ σ C lam : ℝ), 0 < σ → 0 < C → 0 < lam → Finset.sum A (fun n => (f n - μ) ^ 2) ≤ C * (A.card : ℝ) * σ ^ 2 → let B := A.filter (fun n => lam * σ ≤ |f n - μ|); (B.card : ℝ) ≤ (C / lam ^ 2) * (A.card : ℝ)) := by
  intro A f μ σ C lam hσ _ hlam hvar B
  have hlσ : 0 < lam * σ := mul_pos hlam hσ
  have hsum : (B.card : ℝ) * (lam * σ) ^ 2 ≤ C * (A.card : ℝ) * σ ^ 2 := by
    calc
      (B.card : ℝ) * (lam * σ) ^ 2 = ∑ _n ∈ B, (lam * σ) ^ 2 := by simp
      _ ≤ ∑ n ∈ B, (f n - μ) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hle : lam * σ ≤ |f n - μ| :=
          ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hn).2
        have hsq := pow_le_pow_left₀ hlσ.le hle 2
        rwa [sq_abs] at hsq
      _ ≤ ∑ n ∈ A, (f n - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (@Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) A)
          fun _ _ _ => sq_nonneg _
      _ ≤ C * (A.card : ℝ) * σ ^ 2 := hvar
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hlσ)).mpr hsum
  refine hdiv.trans_eq ?_
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp [hσ0, hlam0]
