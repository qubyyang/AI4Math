import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.ExploreSatheSelbergPoissonShellRatioIdentity : (letI := Classical.propDecidable;
∀ (L : ℝ) (k : ℕ), 0 < L → 1 ≤ k → let w := fun j : ℕ => L ^ (j - 1) / (Nat.factorial (j - 1) : ℝ); w (k + 1) = (L / (k : ℝ)) * w k ∧ (w k ≤ w (k + 1) ↔ (k : ℝ) ≤ L) ∧ (∀ m : ℕ, Finset.sum (Finset.Icc 1 m) w ≤ Real.exp L)) := by
  intro L k hL hk
  dsimp only
  set w := fun j : ℕ => L ^ (j - 1) / (Nat.factorial (j - 1) : ℝ)
  have h1 : w (k + 1) = L / (k : ℝ) * w k := by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
    have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ r
    have hne1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
    simp only [w, Nat.add_sub_cancel, pow_succ', hfac]
    field_simp
  have h2 : w k ≤ w (k + 1) ↔ (k : ℝ) ≤ L := by
    have hwk : 0 < w k := div_pos (pow_pos hL _) (Nat.cast_pos.2 (Nat.factorial_pos _))
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    rw [h1]
    constructor
    · intro hle
      have hdiv : 1 ≤ L / (k : ℝ) := by nlinarith
      exact (one_le_div hkpos).1 hdiv
    · intro hle
      have hdiv : 1 ≤ L / (k : ℝ) := (one_le_div hkpos).2 hle
      nlinarith
  have h3 : ∀ m : ℕ, Finset.sum (Finset.Icc 1 m) w ≤ Real.exp L := by
    intro m
    have hsum : Finset.sum (Finset.Icc 1 m) w = ∑ i ∈ Finset.range m, L ^ i / (i.factorial : ℝ) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨i + 1, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
      · intro j _
        rfl
    rw [hsum]
    exact Real.sum_le_exp_of_nonneg (le_of_lt hL) m
  exact ⟨h1, h2, h3⟩
