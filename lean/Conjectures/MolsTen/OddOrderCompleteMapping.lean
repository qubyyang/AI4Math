import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.MolsTen.OddOrderCompleteMapping : (∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → ∃ φ : G → G, (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, φ r₁ - r₁ = φ r₂ - r₂ → r₁ = r₂)) := by
  intro G _ _ hodd
  have hc : (Nat.card G).Coprime 2 := by
    rw [Nat.card_eq_fintype_card]
    exact hodd.coprime_two_right
  have hb : Function.Bijective (fun r : G => (2 : ℕ) • r) :=
    hc.nsmul_right_bijective
  refine ⟨fun r => (2 : ℕ) • r, fun _ _ h => hb.injective h, ?_⟩
  intro r₁ r₂ h
  simpa only [two_nsmul, add_sub_cancel_right] using h
