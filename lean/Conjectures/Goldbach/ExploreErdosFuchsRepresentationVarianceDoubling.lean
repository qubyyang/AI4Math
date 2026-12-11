import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreErdosFuchsRepresentationVarianceDoubling : (letI := Classical.propDecidable;
∀ (N : ℕ) (A : Finset ℕ), A.Nonempty → (∀ a ∈ A, a ≤ N) → let mu : ℝ := (Finset.sum A (fun a => (a : ℝ))) / (A.card : ℝ); Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) = 2 * (A.card : ℝ) * Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) ∧ Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) ≤ (1 / 2) * (A.card : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
  intro N A hA hAN mu
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hzero : ∑ a ∈ A, ((a : ℝ) - mu) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [mu]
    field_simp
    ring
  have hvar :
      Finset.sum A (fun a => Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2)) =
      2 * (A.card : ℝ) * Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) := by
    have hinner : ∀ a ∈ A,
        Finset.sum A (fun b => ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2) =
        (A.card : ℝ) * ((a : ℝ) - mu) ^ 2 + Finset.sum A (fun b => ((b : ℝ) - mu) ^ 2) := by
      intro a _
      have hexp : ∀ b ∈ A,
          ((a : ℝ) + (b : ℝ) - 2 * mu) ^ 2 =
          ((a : ℝ) - mu) ^ 2 + 2 * ((a : ℝ) - mu) * ((b : ℝ) - mu) + ((b : ℝ) - mu) ^ 2 := by
        intro b _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  refine ⟨hvar, ?_⟩
  rw [hvar]
  have hshift :
      Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2) =
      Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) + (A.card : ℝ) * (mu - (N : ℝ) / 2) ^ 2 := by
    have hexp : ∀ a ∈ A,
        ((a : ℝ) - (N : ℝ) / 2) ^ 2 =
        ((a : ℝ) - mu) ^ 2 + 2 * (mu - (N : ℝ) / 2) * ((a : ℝ) - mu) + (mu - (N : ℝ) / 2) ^ 2 := by
      intro a _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hzero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hle_half :
      Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) ≤ (A.card : ℝ) * ((N : ℝ) / 2) ^ 2 := by
    have h1 : Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2) ≤
        Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2) := by
      have hnonneg : 0 ≤ (A.card : ℝ) * (mu - (N : ℝ) / 2) ^ 2 :=
        mul_nonneg hcard_pos.le (sq_nonneg _)
      linarith
    have h2 : Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2) ≤
        (A.card : ℝ) * ((N : ℝ) / 2) ^ 2 := by
      calc Finset.sum A (fun a => ((a : ℝ) - (N : ℝ) / 2) ^ 2)
          ≤ Finset.sum A (fun _ => ((N : ℝ) / 2) ^ 2) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            have haN : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAN a ha
            nlinarith
        _ = (A.card : ℝ) * ((N : ℝ) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    exact h1.trans h2
  calc 2 * (A.card : ℝ) * Finset.sum A (fun a => ((a : ℝ) - mu) ^ 2)
      ≤ 2 * (A.card : ℝ) * ((A.card : ℝ) * ((N : ℝ) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hle_half (by linarith)
    _ = (1 / 2) * (A.card : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
