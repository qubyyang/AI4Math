import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthFkmPolyaVinogradovPrimeTracePowerSaving : (letI := Classical.propDecidable;
∀ (M N : Finset ℕ) (α β : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (q C_off : ℝ),
  2 ≤ q → 0 ≤ C_off →
  (∀ m ∈ M, ‖α m‖ ≤ 1) →
  (∀ n ∈ N, ‖β n‖ ≤ 1) →
  (∀ m ∈ M, ∀ n ∈ N, ‖K m n‖ ≤ 1) →
  (∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ →
    ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ ≤ C_off * ((M.card : ℝ) ^ ((1 : ℝ) / 2)) * (q ^ ((1 : ℝ) / 4))) →
  ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n‖ ^ 2 ≤
    ((M.card : ℝ) ^ 2) * (N.card : ℝ) +
      C_off * ((M.card : ℝ) ^ ((3 : ℝ) / 2)) * ((N.card : ℝ) ^ 2) * (q ^ ((1 : ℝ) / 4))) := by
  intro M N α β K q C_off hq hC hα hβ hK hoff
  let A : ℕ → ℂ := fun m => ∑ n ∈ N, β n * K m n
  let B : ℝ := C_off * ((M.card : ℝ) ^ ((1 : ℝ) / 2)) * (q ^ ((1 : ℝ) / 4))
  have hB0 : 0 ≤ B := by positivity
  have hS_eq : ∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n = ∑ m ∈ M, α m * A m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [A, Finset.mul_sum, mul_assoc]
  have hS_le : ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n‖ ≤ ∑ m ∈ M, ‖A m‖ := by
    rw [hS_eq]
    calc
      ‖∑ m ∈ M, α m * A m‖ ≤ ∑ m ∈ M, ‖α m * A m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ M, ‖A m‖ := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hα m hm)
  have hCS : ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n‖ ^ 2 ≤
      (M.card : ℝ) * ∑ m ∈ M, ‖A m‖ ^ 2 := by
    have hsq : ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n‖ ^ 2 ≤ (∑ m ∈ M, ‖A m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hS_le 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq M (fun _ => (1 : ℝ)) (fun m => ‖A m‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hsq.trans hcs
  have hgram_eq : ((∑ m ∈ M, ‖A m‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        β n₁ * starRingEnd ℂ (β n₂) * ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂) := by
    calc
      ((∑ m ∈ M, ‖A m‖ ^ 2 : ℝ) : ℂ)
        = ∑ m ∈ M, A m * starRingEnd ℂ (A m) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ m ∈ M, ∑ n₁ ∈ N, ∑ n₂ ∈ N,
            β n₁ * starRingEnd ℂ (β n₂) * (K m n₁ * starRingEnd ℂ (K m n₂)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [A, map_sum, map_mul]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            ring
      _ = ∑ n₁ ∈ N, ∑ m ∈ M, ∑ n₂ ∈ N,
            β n₁ * starRingEnd ℂ (β n₂) * (K m n₁ * starRingEnd ℂ (K m n₂)) := by
            rw [Finset.sum_comm]
      _ = ∑ n₁ ∈ N, ∑ n₂ ∈ N, ∑ m ∈ M,
            β n₁ * starRingEnd ℂ (β n₂) * (K m n₁ * starRingEnd ℂ (K m n₂)) := by
            refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
      _ = ∑ n₁ ∈ N, ∑ n₂ ∈ N,
            β n₁ * starRingEnd ℂ (β n₂) * ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂) := by
            refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
            rw [← Finset.mul_sum]
  have hgram_le : ∑ m ∈ M, ‖A m‖ ^ 2 ≤ (M.card : ℝ) * (N.card : ℝ) + ((N.card : ℝ) ^ 2) * B := by
    have hnn : 0 ≤ ∑ m ∈ M, ‖A m‖ ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
    have hnorm_eq : ∑ m ∈ M, ‖A m‖ ^ 2 = ‖((∑ m ∈ M, ‖A m‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hgram_eq]
    calc
      ‖∑ n₁ ∈ N, ∑ n₂ ∈ N,
          β n₁ * starRingEnd ℂ (β n₂) * ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖
        ≤ ∑ n₁ ∈ N, ‖∑ n₂ ∈ N,
            β n₁ * starRingEnd ℂ (β n₂) * ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ n₁ ∈ N, ∑ n₂ ∈ N,
            ‖β n₁ * starRingEnd ℂ (β n₂) * ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ :=
            Finset.sum_le_sum fun n₁ _ => norm_sum_le _ _
      _ ≤ ∑ n₁ ∈ N, ∑ n₂ ∈ N, ((if n₁ = n₂ then (M.card : ℝ) else 0) + B) := by
            refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
            have hβprod : ‖β n₁ * starRingEnd ℂ (β n₂)‖ ≤ 1 := by
              rw [norm_mul, Complex.norm_conj]
              exact (mul_le_mul (hβ n₁ hn₁) (hβ n₂ hn₂) (norm_nonneg _) zero_le_one).trans_eq
                (one_mul 1)
            have h1 : ‖β n₁ * starRingEnd ℂ (β n₂) * ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ ≤
                ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ := by
              rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) hβprod
            refine h1.trans ?_
            by_cases hne : n₁ = n₂
            · simp only [hne, ↓reduceIte]
              have hdiag : ‖∑ m ∈ M, K m n₂ * starRingEnd ℂ (K m n₂)‖ ≤ (M.card : ℝ) := by
                calc
                  ‖∑ m ∈ M, K m n₂ * starRingEnd ℂ (K m n₂)‖
                    ≤ ∑ m ∈ M, ‖K m n₂ * starRingEnd ℂ (K m n₂)‖ := norm_sum_le _ _
                  _ ≤ ∑ _m ∈ M, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun m hm => ?_
                    rw [norm_mul, Complex.norm_conj]
                    exact (mul_le_mul (hK m hm n₂ hn₂) (hK m hm n₂ hn₂) (norm_nonneg _)
                      zero_le_one).trans_eq (one_mul 1)
                  _ = (M.card : ℝ) := by simp
              linarith
            · simp only [hne, ↓reduceIte, zero_add]
              exact hoff n₁ hn₁ n₂ hn₂ hne
      _ = (M.card : ℝ) * (N.card : ℝ) + ((N.card : ℝ) ^ 2) * B := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have hdiag_sum : ∑ n₁ ∈ N, ∑ n₂ ∈ N, (if n₁ = n₂ then (M.card : ℝ) else 0) =
                (M.card : ℝ) * (N.card : ℝ) := by
              have hinner : ∀ n₁ ∈ N,
                  ∑ n₂ ∈ N, (if n₁ = n₂ then (M.card : ℝ) else 0) = (M.card : ℝ) := by
                intro n₁ hn₁
                rw [Finset.sum_ite_eq N n₁ (fun _ => (M.card : ℝ))]
                simp [hn₁]
              rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hdiag_sum]
            ring
  have hmul := mul_le_mul_of_nonneg_left hgram_le (Nat.cast_nonneg M.card)
  have hMpow : (M.card : ℝ) * ((M.card : ℝ) ^ ((1 : ℝ) / 2)) = (M.card : ℝ) ^ ((3 : ℝ) / 2) := by
    by_cases hM0 : M.card = 0
    · simp [hM0]
    · have hMpos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
      conv_lhs => arg 1; rw [← Real.rpow_one (M.card : ℝ)]
      rw [← Real.rpow_add hMpos]
      norm_num
  have hrhs : (M.card : ℝ) * ((M.card : ℝ) * (N.card : ℝ) + ((N.card : ℝ) ^ 2) * B) =
      ((M.card : ℝ) ^ 2) * (N.card : ℝ) +
        C_off * ((M.card : ℝ) ^ ((3 : ℝ) / 2)) * ((N.card : ℝ) ^ 2) * (q ^ ((1 : ℝ) / 4)) := by
    dsimp only [B]
    calc
      (M.card : ℝ) * ((M.card : ℝ) * (N.card : ℝ) +
          (N.card : ℝ) ^ 2 * (C_off * (M.card : ℝ) ^ ((1 : ℝ) / 2) * q ^ ((1 : ℝ) / 4)))
        = (M.card : ℝ) ^ 2 * (N.card : ℝ) +
          C_off * ((M.card : ℝ) * (M.card : ℝ) ^ ((1 : ℝ) / 2)) * (N.card : ℝ) ^ 2 *
            q ^ ((1 : ℝ) / 4) := by ring
      _ = ((M.card : ℝ) ^ 2) * (N.card : ℝ) +
          C_off * ((M.card : ℝ) ^ ((3 : ℝ) / 2)) * ((N.card : ℝ) ^ 2) * (q ^ ((1 : ℝ) / 4)) := by
            rw [hMpow]
  exact hCS.trans (hmul.trans_eq hrhs)
