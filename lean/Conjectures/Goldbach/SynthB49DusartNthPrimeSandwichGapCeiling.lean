import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.SynthB49DusartNthPrimeSandwichGapCeiling : (letI := Classical.propDecidable;
∀ (n : ℕ) (pn pn1 : ℝ),
  6 ≤ n →
  ((n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) < pn) →
  (pn < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) →
  (pn1 < ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)))) →
  ((n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) - (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) = (n : ℝ)) ∧
  (pn1 - pn < (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)) + 1 + 1 / Real.log (n : ℝ))) := by
  intro n pn pn1 hn h1 _ h3
  refine ⟨by ring, ?_⟩
  have hx6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog_diff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hx_pos)
    have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      rw [add_div, div_self (by linarith), add_sub_cancel_left]
    linarith
  have hx_log_diff : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
    calc (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_diff (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  have hloglog_diff :
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) ≤
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hle := Real.log_le_sub_one_of_pos (div_pos hlog1_pos hlog_pos)
    have heq : Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) - 1 =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      rw [sub_div, div_self (by linarith)]
    linarith
  have hx_loglog_diff :
      (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) ≤
        1 / Real.log (n : ℝ) := by
    calc (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)))
        ≤ (n : ℝ) * ((Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hloglog_diff (by linarith)
      _ = ((n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) / Real.log (n : ℝ) := by
          rw [mul_div_assoc]
      _ ≤ 1 / Real.log (n : ℝ) := div_le_div_of_nonneg_right hx_log_diff (by linarith)
  linarith
