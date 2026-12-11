import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreKloostermanFractionBilinearCauchyDoubling : (letI := Classical.propDecidable;
∀ (M N : Finset ℕ) (α β : ℕ → ℂ) (K : ℕ → ℕ → ℂ),
  ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n‖ ^ 2 ≤
    (∑ m ∈ M, ‖α m‖ ^ 2) *
      ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖) := by
  intro M N α β K
  set S : ℕ → ℂ := fun m => ∑ n ∈ N, β n * K m n
  have hfactor :
      ∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n = ∑ m ∈ M, α m * S m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have htri : ‖∑ m ∈ M, α m * S m‖ ≤ ∑ m ∈ M, ‖α m‖ * ‖S m‖ := by
    calc ‖∑ m ∈ M, α m * S m‖
        ≤ ∑ m ∈ M, ‖α m * S m‖ := norm_sum_le _ _
      _ = ∑ m ∈ M, ‖α m‖ * ‖S m‖ := by simp_rw [norm_mul]
  have hcs :
      ‖∑ m ∈ M, α m * S m‖ ^ 2 ≤ (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖S m‖ ^ 2) := by
    calc ‖∑ m ∈ M, α m * S m‖ ^ 2
        ≤ (∑ m ∈ M, ‖α m‖ * ‖S m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖S m‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq M (fun m => ‖α m‖) (fun m => ‖S m‖)
  have hsq_complex :
      ((∑ m ∈ M, ‖S m‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        β n₁ * starRingEnd ℂ (β n₂) * (∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ m ∈ M,
        ((‖S m‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          β n₁ * starRingEnd ℂ (β n₂) * (K m n₁ * starRingEnd ℂ (K m n₂)) := by
      intro m _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [S, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      ring
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [Finset.mul_sum]
  have hnorm_sum :
      ∑ m ∈ M, ‖S m‖ ^ 2 ≤
      ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ := by
    have hnonneg : 0 ≤ ∑ m ∈ M, ‖S m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ => sq_nonneg _
    calc ∑ m ∈ M, ‖S m‖ ^ 2
        = ‖((∑ m ∈ M, ‖S m‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
      _ = ‖∑ n₁ ∈ N, ∑ n₂ ∈ N,
            β n₁ * starRingEnd ℂ (β n₂) * (∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂))‖ := by
          rw [hsq_complex]
      _ ≤ ∑ n₁ ∈ N, ‖∑ n₂ ∈ N,
            β n₁ * starRingEnd ℂ (β n₂) * (∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n₁ ∈ N, ∑ n₂ ∈ N,
            ‖β n₁ * starRingEnd ℂ (β n₂) * (∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂))‖ :=
          Finset.sum_le_sum fun n₁ _ => norm_sum_le _ _
      _ = ∑ n₁ ∈ N, ∑ n₂ ∈ N,
            ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ := by
          refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
  rw [hfactor]
  exact hcs.trans (mul_le_mul_of_nonneg_left hnorm_sum (Finset.sum_nonneg fun m _ => sq_nonneg _))
