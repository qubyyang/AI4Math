import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreBilinearType2CauchySchwarzWeylTransfer : (letI := Classical.propDecidable;
∀ (M K : Finset ℕ) (α β : ℕ → ℂ) (θ : ℝ),
  ‖∑ m ∈ M, ∑ k ∈ K, α m * β k * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k : ℂ)))‖ ^ 2 ≤
    (∑ m ∈ M, ‖α m‖ ^ 2) *
      ∑ k₁ ∈ K, ∑ k₂ ∈ K,
        ‖β k₁‖ * ‖β k₂‖ *
          ‖∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)))‖) := by
  intro M K α β θ
  let f : ℕ → ℂ := fun m => ∑ k ∈ K, β k * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k : ℂ)))
  have hrew : (∑ m ∈ M, ∑ k ∈ K, α m * β k * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k : ℂ)))) =
      ∑ m ∈ M, α m * f m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]
  have h1 : ‖∑ m ∈ M, α m * f m‖ ≤ ∑ m ∈ M, ‖α m‖ * ‖f m‖ := by
    calc ‖∑ m ∈ M, α m * f m‖
        ≤ ∑ m ∈ M, ‖α m * f m‖ := norm_sum_le _ _
      _ = ∑ m ∈ M, ‖α m‖ * ‖f m‖ := Finset.sum_congr rfl fun m _ => norm_mul _ _
  have h2 : ‖∑ m ∈ M, α m * f m‖ ^ 2 ≤ (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖f m‖ ^ 2) := by
    calc ‖∑ m ∈ M, α m * f m‖ ^ 2
        ≤ (∑ m ∈ M, ‖α m‖ * ‖f m‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖f m‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq M (fun m => ‖α m‖) (fun m => ‖f m‖)
  have h3 : (∑ m ∈ M, ‖f m‖ ^ 2) ≤
      ∑ k₁ ∈ K, ∑ k₂ ∈ K,
        ‖β k₁‖ * ‖β k₂‖ *
          ‖∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)))‖ := by
    have hfm : ∀ m ∈ M, ((‖f m‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ K, ∑ k₂ ∈ K,
          β k₁ * starRingEnd ℂ (β k₂) *
            Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) := by
      intro m _
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [f, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      have hconj_exp :
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₂ : ℂ)))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₂ : ℂ)))) := by
        rw [← Complex.exp_conj]
        congr 1
        simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj_exp]
      have hexp_mul :
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₁ : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₂ : ℂ)))) =
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc β k₁ * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₁ : ℂ))) *
            (starRingEnd ℂ (β k₂) * Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₂ : ℂ)))))
          = β k₁ * starRingEnd ℂ (β k₂) *
              (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₁ : ℂ))) *
               Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k₂ : ℂ))))) := by ring
        _ = β k₁ * starRingEnd ℂ (β k₂) *
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) := by
            rw [hexp_mul]
    have hsumC : ((∑ m ∈ M, ‖f m‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ K, ∑ k₂ ∈ K,
          β k₁ * starRingEnd ℂ (β k₂) *
            ∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) := by
      rw [Complex.ofReal_sum]
      calc ∑ m ∈ M, ((‖f m‖ ^ 2 : ℝ) : ℂ)
          = ∑ m ∈ M, ∑ k₁ ∈ K, ∑ k₂ ∈ K,
              β k₁ * starRingEnd ℂ (β k₂) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) :=
            Finset.sum_congr rfl hfm
        _ = ∑ k₁ ∈ K, ∑ m ∈ M, ∑ k₂ ∈ K,
              β k₁ * starRingEnd ℂ (β k₂) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) :=
            Finset.sum_comm
        _ = ∑ k₁ ∈ K, ∑ k₂ ∈ K, ∑ m ∈ M,
              β k₁ * starRingEnd ℂ (β k₂) *
                Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) :=
            Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm
        _ = ∑ k₁ ∈ K, ∑ k₂ ∈ K,
              β k₁ * starRingEnd ℂ (β k₂) *
                ∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ))) := by
            refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
            rw [Finset.mul_sum]
    have hnn : 0 ≤ ∑ m ∈ M, ‖f m‖ ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
    calc ∑ m ∈ M, ‖f m‖ ^ 2
        = ‖((∑ m ∈ M, ‖f m‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ k₁ ∈ K, ∑ k₂ ∈ K,
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)))‖ := by
          rw [hsumC]
      _ ≤ ∑ k₁ ∈ K, ‖∑ k₂ ∈ K,
            β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k₁ ∈ K, ∑ k₂ ∈ K,
            ‖β k₁ * starRingEnd ℂ (β k₂) *
              ∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)))‖ :=
          Finset.sum_le_sum fun k₁ _ => norm_sum_le _ _
      _ = ∑ k₁ ∈ K, ∑ k₂ ∈ K,
            ‖β k₁‖ * ‖β k₂‖ *
              ‖∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)))‖ := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
  exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg fun m _ => sq_nonneg _))
