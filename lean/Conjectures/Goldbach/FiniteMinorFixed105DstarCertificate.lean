import Mathlib

theorem Conjectures.Goldbach.FiniteMinorFixed105DstarCertificate : (∀ (n q a : ℕ) (z : ℤ) (t : ℝ), 4000000000000000000 < n → 30 ∣ n → (n : ℝ) < Real.exp (Real.exp (19 / 5)) → 1 ≤ q → q ≤ 105 → a < q → Nat.Coprime a q → |t - ((a : ℝ) / (q : ℝ) + (z : ℝ))| ≤ (105 / ((q : ℝ) * (n : ℝ))) → 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ Nat.Coprime a q ∧ (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) ∧ (a : ℝ) / (q : ℝ) < 1 ∧ 0 < (105 / ((q : ℝ) * (n : ℝ))) ∧ (105 / ((q : ℝ) * (n : ℝ))) ≤ 105 / (n : ℝ) ∧ Even n ∧ 3 ∣ n ∧ 5 ∣ n ∧ -(9 / 5 : ℝ) * (n : ℝ) ≤ 0) := by
  intro n q a z t hn h30 hexp hq1 hq105 ha hcop hdist
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  refine ⟨hq1, hq105, ha, hcop, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_lt_one hqpos).mpr (by exact_mod_cast ha)
  · exact div_le_div_of_nonneg_left (by norm_num) hnpos (by nlinarith)
  · exact even_iff_two_dvd.mpr (dvd_trans (by norm_num : 2 ∣ 30) h30)
  · exact dvd_trans (by norm_num : 3 ∣ 30) h30
  · exact dvd_trans (by norm_num : 5 ∣ 30) h30
  · nlinarith
