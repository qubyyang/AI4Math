import Mathlib

theorem Conjectures.CenterManuscripts.LocalDenominatorPrecision : (by
  classical
  exact ∀ (K : Type) [Field K] (R : Subring K) (π a b c d : K) (r s : ℕ), π ≠ 0 → a ∈ R → b ∈ R → c ∈ R → d ∈ R → (∃ u ∈ R, u⁻¹ ∈ R ∧ u ≠ 0 ∧ b = π^s*u) → (∃ v ∈ R, v⁻¹ ∈ R ∧ v ≠ 0 ∧ d = π^s*v) → (∃ x ∈ R, a-c = π^(r+2*s)*x) → (∃ y ∈ R, b-d = π^(r+2*s)*y) → ∃ z ∈ R, a/b-c/d = π^r*z) := by
  intro K _ R π a b c d r s hπ _ _ hc hd hbu hdv hac hbd
  obtain ⟨u, _, hui, hu, hbu⟩ := hbu
  obtain ⟨v, _, hvi, hv, hdv⟩ := hdv
  obtain ⟨x, hx, hac⟩ := hac
  obtain ⟨y, hy, hbd⟩ := hbd
  have hb0 : b ≠ 0 := hbu.symm ▸ mul_ne_zero (pow_ne_zero s hπ) hu
  have hd0 : d ≠ 0 := hdv.symm ▸ mul_ne_zero (pow_ne_zero s hπ) hv
  refine ⟨(x * d - c * y) * u⁻¹ * v⁻¹,
    R.mul_mem (R.mul_mem (R.sub_mem (R.mul_mem hx hd) (R.mul_mem hc hy)) hui) hvi, ?_⟩
  calc
    a / b - c / d = ((a - c) * d - c * (b - d)) / (b * d) := by
      field_simp <;> ring
    _ = π ^ r * ((x * d - c * y) * u⁻¹ * v⁻¹) := by
      rw [hac, hbd, pow_add, mul_comm 2 s, pow_mul, hbu, hdv]
      field_simp <;> ring
