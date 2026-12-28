import Mathlib

theorem Conjectures.Goldbach.B13NondividingResidueOuterCertificate : (∀ (n u v c E : ℕ), Even n → 4 ≤ n → 1 ≤ c → c ^ 2 < u * v → Nat.gcd u v ≤ c → E < u → n < 2 * u → u ≤ n → v ≤ n → c ^ 2 < u * v ∧ Nat.gcd u v ≤ c ∧ E < u ∧ ¬ u ≤ E ∧ (1 : ℝ) / 2 < (u : ℝ) / (n : ℝ) ∧ (u : ℝ) / (n : ℝ) ≤ 1 ∧ (0 : ℝ) < 111 / 256 ∧ (111 / 256 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 511 / 768) := by
  intro n u v c E _hn h4 _hc hcu hgcd hE hnu hun _hvn
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (by omega : 0 < n)
  refine ⟨hcu, hgcd, hE, not_le_of_gt hE, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos]
    have hnu' : (n : ℝ) < 2 * (u : ℝ) := by exact_mod_cast hnu
    linarith
  · rw [div_le_one hn_pos]
    exact_mod_cast hun
