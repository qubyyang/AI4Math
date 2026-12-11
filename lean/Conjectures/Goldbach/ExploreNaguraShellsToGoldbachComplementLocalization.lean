import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.ExploreNaguraShellsToGoldbachComplementLocalization : (letI := Classical.propDecidable;
∀ (N k : ℕ) (δ : ℝ) (p : ℕ → ℕ), 1 ≤ N → 1 ≤ k → 0 < δ → (1 + δ) ^ k ≤ 2 → (∀ j : ℕ, j < k → (N : ℝ) * (1 + δ) ^ j < (p j : ℝ) ∧ (p j : ℝ) ≤ (N : ℝ) * (1 + δ) ^ (j + 1)) → (∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ < k → p j₁ < p j₂ ∧ 2 * N - p j₂ < 2 * N - p j₁) ∧ (∀ j : ℕ, j < k → p j ≤ 2 * N ∧ 2 * N - p j < N)) := by
  intro N k δ p hN _ hδ hpow hshell
  have h1δ : (1 : ℝ) ≤ 1 + δ := by linarith
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hbounds : ∀ j : ℕ, j < k → N < p j ∧ p j ≤ 2 * N := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := hshell j hj
    have hpow_ge : (1 : ℝ) ≤ (1 + δ) ^ j := one_le_pow₀ h1δ
    have hpow_le : (1 + δ) ^ (j + 1) ≤ 2 :=
      (pow_le_pow_right₀ h1δ (Nat.succ_le_of_lt hj)).trans hpow
    have hlo' : (N : ℝ) < (p j : ℝ) := by
      have : (N : ℝ) ≤ (N : ℝ) * (1 + δ) ^ j := by nlinarith
      linarith
    have hhi' : (p j : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  constructor
  · intro j₁ j₂ hlt h2k
    have h1k : j₁ < k := Nat.lt_trans hlt h2k
    have hhi1 : (p j₁ : ℝ) ≤ (N : ℝ) * (1 + δ) ^ (j₁ + 1) := (hshell j₁ h1k).2
    have hlo2 : (N : ℝ) * (1 + δ) ^ j₂ < (p j₂ : ℝ) := (hshell j₂ h2k).1
    have hpow_le : (1 + δ) ^ (j₁ + 1) ≤ (1 + δ) ^ j₂ :=
      pow_le_pow_right₀ h1δ (Nat.succ_le_of_lt hlt)
    have hp_lt_real : (p j₁ : ℝ) < (p j₂ : ℝ) := by
      have : (N : ℝ) * (1 + δ) ^ (j₁ + 1) ≤ (N : ℝ) * (1 + δ) ^ j₂ :=
        mul_le_mul_of_nonneg_left hpow_le hNpos
      linarith
    have hp_lt : p j₁ < p j₂ := by exact_mod_cast hp_lt_real
    have h2le : p j₂ ≤ 2 * N := (hbounds j₂ h2k).2
    exact ⟨hp_lt, by omega⟩
  · intro j hj
    obtain ⟨hgt, hle⟩ := hbounds j hj
    exact ⟨hle, by omega⟩
