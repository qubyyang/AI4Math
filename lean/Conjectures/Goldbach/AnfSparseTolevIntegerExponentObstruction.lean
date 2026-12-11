import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Conjectures.Goldbach.AnfSparseTolevIntegerExponentObstruction : (by
  classical
  exact
    ∀ d : ℕ, 1 ≤ d →
      ∀ η₀ : ℝ, ∃ η : ℝ, η₀ ≤ η ∧
        ∀ p₁ p₂ p₃ : ℕ, p₁.Prime → p₂.Prime → p₃.Prime →
          (1 : ℝ) / 2 ≤ |(p₁ : ℝ) ^ (d : ℝ) + (p₂ : ℝ) ^ (d : ℝ) + (p₃ : ℝ) ^ (d : ℝ) - η|) := by
  intro d _ η₀
  refine ⟨(⌈η₀⌉ : ℝ) + 1 / 2, ?_, ?_⟩
  · have h := Int.le_ceil η₀
    linarith
  · intro p₁ p₂ p₃ _ _ _
    let n : ℤ := (p₁ ^ d + p₂ ^ d + p₃ ^ d : ℕ)
    have hsum : (p₁ : ℝ) ^ (d : ℝ) + (p₂ : ℝ) ^ (d : ℝ) +
        (p₃ : ℝ) ^ (d : ℝ) = (n : ℝ) := by
      change _ = ((↑(p₁ ^ d + p₂ ^ d + p₃ ^ d : ℕ) : ℤ) : ℝ)
      rw [Int.cast_natCast]
      simp only [Real.rpow_natCast, Nat.cast_add, Nat.cast_pow]
    rw [hsum]
    rcases le_or_gt n ⌈η₀⌉ with h | h
    · have h' : (n : ℝ) ≤ (⌈η₀⌉ : ℝ) := Int.cast_le.mpr h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (⌈η₀⌉ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show ⌈η₀⌉ + 1 ≤ n by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
