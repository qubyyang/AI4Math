import Mathlib

theorem Conjectures.CenterManuscripts.UnitEnlargeSupport : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (b : K), b ≠ 0 → IsIntegral ℤ b → let U := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((b)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((b)^n*x⁻¹); ∀ m : ℕ, 0 < m → IsIntegral ℤ ((m : K) / b) → let V := fun x : K => x ≠ 0 ∧ (∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x)) ∧ ∃ n : ℕ, IsIntegral ℤ ((m : K)^n*x⁻¹); ∀ x : K, U x → V x) := by
  intro K _ _ b hb _ U m _ hmb V x hx
  have enlarge (y : K) (hy : ∃ n : ℕ, IsIntegral ℤ (b ^ n * y)) :
      ∃ n : ℕ, IsIntegral ℤ ((m : K) ^ n * y) := by
    obtain ⟨n, hn⟩ := hy
    have h := (hmb.pow n).mul hn
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hb] at h
    exact ⟨n, h⟩
  exact ⟨hx.1, enlarge x hx.2.1, enlarge x⁻¹ hx.2.2⟩
