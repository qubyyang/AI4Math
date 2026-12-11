import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.SynthB49DeligneInghamDusartSpectralGate : (letI := Classical.propDecidable;
∀ (p n : ℕ) (tau_p T C4 I4 mu_V pn pn1 : ℝ),
  Nat.Prime p → 6 ≤ n → 2 ≤ T → 0 < C4 → 0 ≤ mu_V →
  (|tau_p| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) →
  (I4 ≤ C4 * T * (Real.log T) ^ 4) →
  ((T ^ ((1 : ℝ) / 4)) ^ 4 * mu_V ≤ I4) →
  ((n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) < pn) →
  (pn1 < ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)))) →
  let lam2 : ℝ := (tau_p / (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 - 1;
  (-1 ≤ lam2 ∧ lam2 ≤ 3) ∧
  (mu_V ≤ C4 * (Real.log T) ^ 4) ∧
  (pn1 - pn < (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)) + 1 + 1 / Real.log (n : ℝ))) := by
  intro p n tau_p T C4 I4 mu_V pn pn1 hp hn hT _hC4 _hmu htau hI4 hmuI4 hpn hpn1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp.pos
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos hp_pos _
    have hdiv_le : |tau_p / (p : ℝ) ^ ((11 : ℝ) / 2)| ≤ 2 := by
      rw [abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
      exact htau
    have hsq_le : (tau_p / (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 ≤ 4 := by
      have habs := abs_le.1 hdiv_le
      nlinarith
    have hsq_nn : 0 ≤ (tau_p / (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 := sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  · have hTpos : 0 < T := by linarith
    have hT4 : (T ^ ((1 : ℝ) / 4)) ^ 4 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTpos)]
      norm_num
    rw [hT4] at hmuI4
    have hle : T * mu_V ≤ T * (C4 * (Real.log T) ^ 4) := by
      calc
        T * mu_V ≤ I4 := hmuI4
        _ ≤ C4 * T * (Real.log T) ^ 4 := hI4
        _ = T * (C4 * (Real.log T) ^ 4) := by ring
    exact le_of_mul_le_mul_left hle hTpos
  · have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hlogn1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hdiff1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (ne_of_gt hn1pos) (ne_of_gt hnpos)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
      have hsimp : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
      linarith
    have hterm1 : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hdiff1 (le_of_lt hnpos)
      have hsimp : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
      linarith
    have hdiff2 : Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) ≤
        (1 / (n : ℝ)) / Real.log (n : ℝ) := by
      rw [← Real.log_div (ne_of_gt hlogn1_pos) (ne_of_gt hlogn_pos)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hlogn1_pos hlogn_pos)
      have hsimp : Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) - 1 =
          (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        field_simp
      have hdiv_le : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) ≤
          (1 / (n : ℝ)) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hdiff1 (le_of_lt hlogn_pos)
      linarith
    have hterm2 : (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) ≤
        1 / Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hdiff2 (le_of_lt hnpos)
      have hsimp : (n : ℝ) * ((1 / (n : ℝ)) / Real.log (n : ℝ)) = 1 / Real.log (n : ℝ) := by
        field_simp
      linarith
    have hident :
        ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1))) -
            (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 1) =
          (n : ℝ) + Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 1)) +
            (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) +
            (n : ℝ) * (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) := by
      ring
    linarith
