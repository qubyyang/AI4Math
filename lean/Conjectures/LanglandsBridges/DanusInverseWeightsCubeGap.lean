import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

theorem Conjectures.LanglandsBridges.DanusInverseWeightsCubeGap : (by
  classical
  exact
    ∀ (x : Fin 13 → ℝ), (∀ i, 0 < x i) →
      let u := ∑ i, (x i + (x i)⁻¹)
      let s := ∑ i, ((x i)^3 + ((x i)⁻¹)^3)
      26 ≤ u ∧ 16 * u^2 ≤ (2 / 3 : ℝ) * (u^3 - s) ∧
        12 * u^2 + 3 * u < (2 / 3 : ℝ) * (u^3 - s)) := by
  classical
  intro x hx
  let w : Fin 13 → ℝ := fun i => x i + (x i)⁻¹
  let u : ℝ := ∑ i, w i
  let s : ℝ := ∑ i, ((x i)^3 + ((x i)⁻¹)^3)
  change 26 ≤ u ∧ 16 * u^2 ≤ (2 / 3 : ℝ) * (u^3 - s) ∧
    12 * u^2 + 3 * u < (2 / 3 : ℝ) * (u^3 - s)

  have hinv (i : Fin 13) : 0 < (x i)⁻¹ := inv_pos.mpr (hx i)
  have hw (i : Fin 13) : 2 ≤ w i := by
    have hcancel : (x i)⁻¹ * x i = 1 := inv_mul_cancel₀ (ne_of_gt (hx i))
    have hmul : 0 ≤ (w i - 2) * x i := by
      dsimp only [w]
      nlinarith only [sq_nonneg (x i - 1), hcancel]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hmul (hx i))

  have hsum (t : Finset (Fin 13)) : (t.card : ℝ) * 2 ≤ ∑ i ∈ t, w i := by
    calc
      (t.card : ℝ) * 2 = ∑ _i ∈ t, (2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hw i)
  have hu : 26 ≤ u := by
    have h := hsum (Finset.univ : Finset (Fin 13))
    rw [Finset.card_fin] at h
    norm_num at h
    exact h
  have hwUpper (i : Fin 13) : w i ≤ u - 24 := by
    have hi := Finset.mem_univ i
    have h := hsum ((Finset.univ : Finset (Fin 13)).erase i)
    rw [Finset.card_erase_of_mem hi, Finset.card_fin] at h
    norm_num at h
    have herase : (∑ j ∈ (Finset.univ : Finset (Fin 13)).erase i, w j) + w i = u :=
      Finset.sum_erase_add Finset.univ w hi
    linarith only [h, herase]

  have hsq : (∑ i, (w i)^2) ≤ u^2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := w)
      (fun i _ => le_trans (by norm_num) (hw i))
  have hcube (i : Fin 13) : (x i)^3 + ((x i)⁻¹)^3 ≤ (u - 24) * (w i)^2 := by
    calc
      _ ≤ (w i)^3 := pow_add_pow_le (hx i).le (hinv i).le (by norm_num)
      _ = w i * (w i)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hwUpper i) (sq_nonneg _)
  have hs : s ≤ (u - 24) * u^2 := by
    calc
      s ≤ ∑ i, (u - 24) * (w i)^2 := Finset.sum_le_sum (fun i _ => hcube i)
      _ = (u - 24) * ∑ i, (w i)^2 := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by linarith only [hu])

  have hgap : 16 * u^2 ≤ (2 / 3 : ℝ) * (u^3 - s) := by
    nlinarith only [hs]
  have hlinear : 3 * u < 4 * u^2 := by
    calc
      3 * u < (4 * u) * u :=
        mul_lt_mul_of_pos_right (by linarith only [hu]) (by linarith only [hu])
      _ = 4 * u^2 := by ring
  have hstrict : 12 * u^2 + 3 * u < 16 * u^2 := by
    linarith only [hlinear]
  exact ⟨hu, hgap, hstrict.trans_le hgap⟩
