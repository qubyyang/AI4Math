import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreSelbergQuadraticFormDiagonalizationMinimum : (letI := Classical.propDecidable;
∀ (D : Finset ℕ) (g y : ℕ → ℝ), D.Nonempty → (∀ d ∈ D, 0 < g d) → Finset.sum D y = 1 → (Finset.sum D g)⁻¹ ≤ Finset.sum D (fun d => (y d) ^ 2 / g d) ∧ (Finset.sum D (fun d => (y d) ^ 2 / g d) = (Finset.sum D g)⁻¹ ↔ ∀ d ∈ D, y d = g d / Finset.sum D g)) := by
  intro D g y hD hg hy
  set G : ℝ := ∑ d ∈ D, g d
  have hGpos : 0 < G := Finset.sum_pos hg hD
  have hG0 : G ≠ 0 := hGpos.ne'
  have hid :
      (∑ d ∈ D, (y d - g d / G) ^ 2 / g d) =
      (∑ d ∈ D, (y d) ^ 2 / g d) - G⁻¹ := by
    have hterm : ∀ d ∈ D,
        (y d - g d / G) ^ 2 / g d = (y d) ^ 2 / g d - 2 * y d / G + g d / G ^ 2 := by
      intro d hd
      have hgd : g d ≠ 0 := (hg d hd).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ d ∈ D, 2 * y d / G) = 2 / G := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hy]
      ring
    have h2 : (∑ d ∈ D, g d / G ^ 2) = G⁻¹ := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      change G * (G ^ 2)⁻¹ = G⁻¹
      field_simp
    rw [h1, h2]
    field_simp
    ring
  have hnonneg : ∀ d ∈ D, 0 ≤ (y d - g d / G) ^ 2 / g d :=
    fun d hd => div_nonneg (sq_nonneg _) (hg d hd).le
  have hsum_nonneg : 0 ≤ ∑ d ∈ D, (y d - g d / G) ^ 2 / g d :=
    Finset.sum_nonneg hnonneg
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq d hd
    have hzero : ∑ d ∈ D, (y d - g d / G) ^ 2 / g d = 0 := by linarith
    have hd0 : (y d - g d / G) ^ 2 / g d = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero d hd
    have hsq0 : (y d - g d / G) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hd0).resolve_right (hg d hd).ne'
    have hsub0 : y d - g d / G = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  · intro hall
    have hzero : ∑ d ∈ D, (y d - g d / G) ^ 2 / g d = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [hall d hd, sub_self, zero_pow two_ne_zero, zero_div]
    linarith
