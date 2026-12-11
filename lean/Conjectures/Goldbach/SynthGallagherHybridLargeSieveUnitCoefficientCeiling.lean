import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.SynthGallagherHybridLargeSieveUnitCoefficientCeiling : (letI := Classical.propDecidable;
∀ (I F : Finset ℕ) (a S : ℕ → ℂ) (N Q T : ℝ),
  1 ≤ N → 1 ≤ Q → 1 ≤ T → (I.card : ℝ) ≤ N → Q ^ 2 * T ≤ N →
  (∀ n ∈ I, ‖a n‖ ≤ 1) →
  (∑ j ∈ F, ‖S j‖ ^ 2) ≤ (N + Q ^ 2 * T) * (∑ n ∈ I, ‖a n‖ ^ 2) →
  ((∑ j ∈ F, ‖S j‖ ^ 2) ≤ 2 * (N ^ 2)) ∧
  ((∑ j ∈ F, ‖S j‖) ^ 2 ≤ 2 * (F.card : ℝ) * (N ^ 2))) := by
  intro I F a S N Q T hN _hQ _hT hI hQT ha hls
  have ha2 : ∑ n ∈ I, ‖a n‖ ^ 2 ≤ N := by
    calc ∑ n ∈ I, ‖a n‖ ^ 2
        ≤ ∑ _n ∈ I, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 : ‖a n‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2
          simpa using h1
      _ = (I.card : ℝ) := by simp
      _ ≤ N := hI
  have ha2_nonneg : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => sq_nonneg _
  have h1 : ∑ j ∈ F, ‖S j‖ ^ 2 ≤ 2 * (N ^ 2) := by
    calc ∑ j ∈ F, ‖S j‖ ^ 2
        ≤ (N + Q ^ 2 * T) * (∑ n ∈ I, ‖a n‖ ^ 2) := hls
      _ ≤ (2 * N) * N := mul_le_mul (by linarith) ha2 ha2_nonneg (by linarith)
      _ = 2 * (N ^ 2) := by ring
  refine ⟨h1, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun j => ‖S j‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hF0 : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
  calc (∑ j ∈ F, ‖S j‖) ^ 2
      ≤ (F.card : ℝ) * (∑ j ∈ F, ‖S j‖ ^ 2) := hcs
    _ ≤ (F.card : ℝ) * (2 * (N ^ 2)) := mul_le_mul_of_nonneg_left h1 hF0
    _ = 2 * (F.card : ℝ) * (N ^ 2) := by ring
