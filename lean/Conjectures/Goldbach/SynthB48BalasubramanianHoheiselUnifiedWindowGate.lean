import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB48BalasubramanianHoheiselUnifiedWindowGate : (letI := Classical.propDecidable;
((5 : ℝ) / 12 < (19 : ℝ) / 40 ∧ (19 : ℝ) / 40 - (5 : ℝ) / 12 = (7 : ℝ) / 120) ∧
(∀ (I E S1 : ℝ → ℝ) (C_B C_L T : ℝ),
  0 < C_B → 0 < C_L → 2 * Real.pi * Real.exp 1 ≤ T → Real.exp (Real.exp 1) ≤ T →
  let H : ℝ := T ^ ((19 : ℝ) / 40);
  H ≤ T → (3 * C_B < T ^ ((7 : ℝ) / 120)) →
  (2 * C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 < H) →
  (∀ x : ℝ, 1 ≤ x → I x = x * Real.log (x / (2 * Real.pi)) + E x) →
  (∀ x : ℝ, 1 ≤ x → |E x| ≤ C_B * x ^ ((5 : ℝ) / 12)) →
  (∀ x : ℝ, Real.exp (Real.exp 1) ≤ x → |S1 x| ≤ C_L * Real.log x / (Real.log (Real.log x)) ^ 2) →
  (0 < I (T + H) - I T) ∧ (|(S1 (T + H) - S1 T) / H| < 1) ∧
  (((1 : ℝ) / 2) * T ^ ((19 : ℝ) / 40) - 1 < ((Nat.floor (T / (2 * T ^ ((21 : ℝ) / 40))) : ℕ) : ℝ)))) := by
  refine ⟨by norm_num, ?_⟩
  intro I E S1 C_B C_L T hCB hCL hTpi hTee
  dsimp only
  set H : ℝ := T ^ ((19 : ℝ) / 40)
  intro hHT h3CB hS1win hI hE hS1
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hexp1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
  have hT1 : (1 : ℝ) ≤ T := by nlinarith
  have hTpos : (0 : ℝ) < T := by linarith
  have hHpos : (0 : ℝ) < H := Real.rpow_pos_of_pos hTpos _
  have hTH1 : (1 : ℝ) ≤ T + H := by linarith
  have hTH_le : T + H ≤ 2 * T := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hI (T + H) hTH1, hI T hT1]
    have hlogT_ge1 : (1 : ℝ) ≤ Real.log (T / (2 * Real.pi)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlog_mono : Real.log (T / (2 * Real.pi)) ≤ Real.log ((T + H) / (2 * Real.pi)) := by
      refine Real.log_le_log (by positivity) ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hmain : H ≤ (T + H) * Real.log ((T + H) / (2 * Real.pi)) - T * Real.log (T / (2 * Real.pi)) := by
      have h1 : (T + H) * Real.log (T / (2 * Real.pi)) ≤ (T + H) * Real.log ((T + H) / (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hlog_mono (by linarith)
      nlinarith
    have hET : |E T| ≤ C_B * T ^ ((5 : ℝ) / 12) := hE T hT1
    have hETH : |E (T + H)| ≤ C_B * (T + H) ^ ((5 : ℝ) / 12) := hE (T + H) hTH1
    have hTH_pow : (T + H) ^ ((5 : ℝ) / 12) ≤ 2 * T ^ ((5 : ℝ) / 12) := by
      calc
        (T + H) ^ ((5 : ℝ) / 12) ≤ (2 * T) ^ ((5 : ℝ) / 12) :=
          Real.rpow_le_rpow (by linarith) hTH_le (by norm_num)
        _ = (2 : ℝ) ^ ((5 : ℝ) / 12) * T ^ ((5 : ℝ) / 12) :=
          Real.mul_rpow (by norm_num) (le_of_lt hTpos)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * T ^ ((5 : ℝ) / 12) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hTpos) _)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 * T ^ ((5 : ℝ) / 12) := by simp
    have herr_lt : |E (T + H)| + |E T| < H := by
      have hsum : |E (T + H)| + |E T| ≤ 3 * C_B * T ^ ((5 : ℝ) / 12) := by
        have : C_B * (T + H) ^ ((5 : ℝ) / 12) ≤ C_B * (2 * T ^ ((5 : ℝ) / 12)) :=
          mul_le_mul_of_nonneg_left hTH_pow (le_of_lt hCB)
        linarith
      have hprod : T ^ ((7 : ℝ) / 120) * T ^ ((5 : ℝ) / 12) = H := by
        rw [← Real.rpow_add hTpos]
        norm_num [H]
      have hstrict : 3 * C_B * T ^ ((5 : ℝ) / 12) < T ^ ((7 : ℝ) / 120) * T ^ ((5 : ℝ) / 12) :=
        mul_lt_mul_of_pos_right h3CB (Real.rpow_pos_of_pos hTpos _)
      linarith
    have hlo1 : -|E (T + H)| ≤ E (T + H) := neg_abs_le (E (T + H))
    have hhi2 : E T ≤ |E T| := le_abs_self (E T)
    linarith
  · have hTHee : Real.exp (Real.exp 1) ≤ T + H := by linarith
    have hlogT_ge : Real.exp 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hTpos]
      exact hTee
    have hlogT_pos : 0 < Real.log T := by linarith
    have hloglogT_ge : (1 : ℝ) ≤ Real.log (Real.log T) := by
      rw [Real.le_log_iff_exp_le hlogT_pos]
      exact hlogT_ge
    have hloglogT_pos : 0 < Real.log (Real.log T) := by linarith
    have hlogTH_le : Real.log (T + H) ≤ Real.log (2 * T) :=
      Real.log_le_log (by linarith) hTH_le
    have hlogT_le : Real.log T ≤ Real.log (2 * T) :=
      Real.log_le_log hTpos (by linarith)
    have hlogT_le_TH : Real.log T ≤ Real.log (T + H) :=
      Real.log_le_log hTpos (by linarith)
    have hloglog_mono : Real.log (Real.log T) ≤ Real.log (Real.log (T + H)) :=
      Real.log_le_log hlogT_pos hlogT_le_TH
    have hsq_mono : (Real.log (Real.log T)) ^ 2 ≤ (Real.log (Real.log (T + H))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hloglogT_pos) hloglog_mono 2
    have hS1T : |S1 T| ≤ C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 := by
      refine le_trans (hS1 T hTee) ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hlogT_le (le_of_lt hCL)
    have hS1TH : |S1 (T + H)| ≤ C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 := by
      refine le_trans (hS1 (T + H) hTHee) ?_
      have hlog2T_nn : 0 ≤ Real.log (2 * T) := le_trans (le_of_lt hlogT_pos) hlogT_le
      refine div_le_div₀ (mul_nonneg (le_of_lt hCL) hlog2T_nn) ?_ (by positivity) hsq_mono
      exact mul_le_mul_of_nonneg_left hlogTH_le (le_of_lt hCL)
    have hdiff_lt : |S1 (T + H) - S1 T| < H := by
      have htri : |S1 (T + H) - S1 T| ≤ |S1 (T + H)| + |S1 T| := abs_sub _ _
      have hlin : 2 * C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 =
          C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 +
            C_L * Real.log (2 * T) / (Real.log (Real.log T)) ^ 2 := by ring
      linarith
    rw [abs_div, abs_of_pos hHpos, div_lt_one hHpos]
    exact hdiff_lt
  · have hratio : T / (2 * T ^ ((21 : ℝ) / 40)) = ((1 : ℝ) / 2) * T ^ ((19 : ℝ) / 40) := by
      have hT21_pos : 0 < T ^ ((21 : ℝ) / 40) := Real.rpow_pos_of_pos hTpos _
      rw [div_eq_iff (by positivity)]
      calc
        T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ = T ^ (((19 : ℝ) / 40) + ((21 : ℝ) / 40)) := by norm_num
        _ = T ^ ((19 : ℝ) / 40) * T ^ ((21 : ℝ) / 40) := Real.rpow_add hTpos _ _
        _ = ((1 : ℝ) / 2) * T ^ ((19 : ℝ) / 40) * (2 * T ^ ((21 : ℝ) / 40)) := by ring
    rw [hratio]
    exact Nat.sub_one_lt_floor _
