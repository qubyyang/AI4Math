import Mathlib

theorem Conjectures.Goldbach.ExploreLargeValuesDyadicZeroCountAggregation : (letI := Classical.propDecidable;
∀ (T σ B C₀ D : ℝ) (J : Finset ℕ) (Z : Finset ℕ) (Z_cls : ℕ → Finset ℕ),
  16 ≤ T → ((1 : ℝ) / 2) ≤ σ → σ < 1 → 0 < B → 0 ≤ C₀ → 0 ≤ D →
  (J.card : ℝ) ≤ (Real.log T) ^ 2 →
  Z ⊆ J.biUnion Z_cls →
  (∀ j ∈ J, ((Z_cls j).card : ℝ) ≤ C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) →
  (Z.card : ℝ) ≤ C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ (D + 2))) := by
  intro T σ B C₀ D J Z Z_cls hT _hσ1 _hσ2 _hB hC₀ _hD hJ hcov hcls
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hM : 0 ≤ C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D) := by
    have h1 : 0 ≤ T ^ (B * (1 - σ)) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ (Real.log T) ^ D := Real.rpow_nonneg (le_of_lt hlog) _
    exact mul_nonneg (mul_nonneg hC₀ h1) h2
  have hcard_nat : Z.card ≤ ∑ j ∈ J, (Z_cls j).card :=
    le_trans (Finset.card_le_card hcov)
      (@Finset.card_biUnion_le _ _ (fun a b => Classical.propDecidable (a = b)) J Z_cls)
  have hcard_real : (Z.card : ℝ) ≤ ∑ j ∈ J, ((Z_cls j).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum :
      (∑ j ∈ J, ((Z_cls j).card : ℝ)) ≤
        (J.card : ℝ) * (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) := by
    calc
      (∑ j ∈ J, ((Z_cls j).card : ℝ))
          ≤ ∑ _j ∈ J, (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) :=
            Finset.sum_le_sum hcls
      _ = (J.card : ℝ) * (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hrpow : (Real.log T) ^ (D + 2) = (Real.log T) ^ D * (Real.log T) ^ 2 := by
    rw [Real.rpow_add hlog, Real.rpow_two]
  calc
    (Z.card : ℝ) ≤ ∑ j ∈ J, ((Z_cls j).card : ℝ) := hcard_real
    _ ≤ (J.card : ℝ) * (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) := hsum
    _ ≤ (Real.log T) ^ 2 * (C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D)) :=
          mul_le_mul_of_nonneg_right hJ hM
    _ = C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ D * (Real.log T) ^ 2) := by ring
    _ = C₀ * (T ^ (B * (1 - σ))) * ((Real.log T) ^ (D + 2)) := by rw [← hrpow]
