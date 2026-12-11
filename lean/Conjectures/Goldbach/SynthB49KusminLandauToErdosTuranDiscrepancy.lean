import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private lemma harmonic_Icc_le_one_add_log (H : ℕ) (hH : 1 ≤ H) :
    Finset.sum (Finset.Icc 1 H) (fun h => (1 : ℝ) / (h : ℝ)) ≤ 1 + Real.log (H : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, H = m + 1 := ⟨H - 1, by omega⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit :
        Finset.sum (Finset.Icc 1 (m + 1 + 1)) (fun h => (1 : ℝ) / (h : ℝ)) =
          Finset.sum (Finset.Icc 1 (m + 1)) (fun h => (1 : ℝ) / (h : ℝ)) +
            (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) := by
      have hsub : Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 + 1 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_insert hnotmem, add_comm]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm2_pos)
      rw [Real.log_div (ne_of_gt hm1_pos) (ne_of_gt hm2_pos)] at hlog
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hsimp : ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1 =
          -((1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) := by
        rw [hcast]
        field_simp
        ring
      linarith
    have ih' := ih (by omega)
    rw [hsplit]
    linarith

theorem Conjectures.Goldbach.SynthB49KusminLandauToErdosTuranDiscrepancy : (letI := Classical.propDecidable;
∀ (H N : ℕ) (S_abs : ℕ → ℝ) (D_N C_ET lam0 : ℝ),
  1 ≤ H → 1 ≤ N → 0 < C_ET → 0 < lam0 →
  (∀ h ∈ Finset.Icc 1 H, 0 ≤ S_abs h ∧ S_abs h ≤ 2 / lam0) →
  (D_N ≤ C_ET * ((1 : ℝ) / (H : ℝ) + ((1 : ℝ) / (N : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * S_abs h))) →
  (D_N ≤ C_ET * ((1 : ℝ) / (H : ℝ) + 2 * (1 + Real.log (H : ℝ)) / (lam0 * (N : ℝ)))) ∧
  ((1 ≤ lam0 * (N : ℝ) ∧ Real.sqrt (lam0 * (N : ℝ)) ≤ (H : ℝ)) →
    (1 : ℝ) / (H : ℝ) ≤ 1 / Real.sqrt (lam0 * (N : ℝ)))) := by
  intro H N S_abs D_N C_ET lam0 hH hN hCET hlam hS hDN
  constructor
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hsum_le :
        Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * S_abs h) ≤
          (2 / lam0) * (1 + Real.log (H : ℝ)) := by
      calc
        Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * S_abs h)
            ≤ Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * (2 / lam0)) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hhpos : (0 : ℝ) ≤ (1 : ℝ) / (h : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left (hS h hh).2 hhpos
        _ = (2 / lam0) * Finset.sum (Finset.Icc 1 H) (fun h => (1 : ℝ) / (h : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => by ring
        _ ≤ (2 / lam0) * (1 + Real.log (H : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (harmonic_Icc_le_one_add_log H hH) (by positivity)
    have hterm :
        ((1 : ℝ) / (N : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * S_abs h) ≤
          2 * (1 + Real.log (H : ℝ)) / (lam0 * (N : ℝ)) := by
      calc
        ((1 : ℝ) / (N : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * S_abs h)
            ≤ ((1 : ℝ) / (N : ℝ)) * ((2 / lam0) * (1 + Real.log (H : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 2 * (1 + Real.log (H : ℝ)) / (lam0 * (N : ℝ)) := by ring
    refine le_trans hDN ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hCET)
  · rintro ⟨h1, hHge⟩
    have hsqrt_pos : 0 < Real.sqrt (lam0 * (N : ℝ)) := Real.sqrt_pos.2 (by linarith)
    exact one_div_le_one_div_of_le hsqrt_pos hHge
