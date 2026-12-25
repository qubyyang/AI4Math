import Mathlib

theorem Conjectures.MolsTen.NormalizedSecondRowDerangement : (∀ n : ℕ, ∀ X Y : Fin n → Fin n → Fin n, (∀ r c₁ c₂, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → ∀ r₀ r : Fin n, (∀ c, X r₀ c = c) → (∀ c, Y r₀ c = c) → r ≠ r₀ → ∀ c, X r c ≠ c ∧ Y r c ≠ c ∧ X r c ≠ Y r c) := by
  intro n X Y h r₀ r hx hy hr c
  obtain ⟨_, hXcol, _, hYcol, horth⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    exact hr (hXcol r r₀ c (heq.trans (hx c).symm))
  · intro heq
    exact hr (hYcol r r₀ c (heq.trans (hy c).symm))
  · intro heq
    exact hr (horth r c r₀ (Y r c) (heq.trans (hx (Y r c)).symm)
      (hy (Y r c)).symm).1
