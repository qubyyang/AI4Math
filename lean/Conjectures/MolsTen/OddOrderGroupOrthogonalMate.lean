import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement

theorem Conjectures.MolsTen.OddOrderGroupOrthogonalMate : (∀ (G : Type) [Group G] [Fintype G], Odd (Fintype.card G) → ∃ Y : G → G → G, (∀ r c₁ c₂ : G, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : G, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : G, r₁ * c₁ = r₂ * c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) := by
  intro G _ _ hodd
  have hcop : (Nat.card G).Coprime 2 := by
    rw [Nat.card_eq_fintype_card, Nat.coprime_two_right]
    exact hodd
  refine ⟨fun r c => r * c ^ 2, ?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact (Nat.Coprime.pow_left_bijective (G := G) hcop).1 (mul_left_cancel h)
  · intro r₁ r₂ c h
    exact mul_right_cancel h
  · intro r₁ c₁ r₂ c₂ hprod hmate
    change r₁ * c₁ ^ 2 = r₂ * c₂ ^ 2 at hmate
    rw [pow_two, pow_two, ← mul_assoc, ← mul_assoc, hprod] at hmate
    have hc : c₁ = c₂ := mul_left_cancel hmate
    rw [hc] at hprod
    exact ⟨mul_right_cancel hprod, hc⟩
