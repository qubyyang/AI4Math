import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement

theorem Conjectures.MolsTen.OddOrderGroupCompleteMappingExplicit : (∀ (G : Type) [Group G] [Fintype G], Odd (Fintype.card G) → (∀ r₁ r₂ : G, r₁ * r₁ = r₂ * r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, (r₁ * r₁) * r₁⁻¹ = (r₂ * r₂) * r₂⁻¹ → r₁ = r₂)) := by
  intro G _ _ hodd
  constructor
  · have hc : (Nat.card G).Coprime 2 := by
      rw [Nat.card_eq_fintype_card, Nat.coprime_two_right]
      exact hodd
    intro r₁ r₂ h
    apply hc.pow_left_bijective.injective
    simpa only [pow_two] using h
  · intro r₁ r₂ h
    simpa only [mul_inv_cancel_right] using h
