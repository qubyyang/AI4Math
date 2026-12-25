import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fin.Basic

theorem Conjectures.MolsTen.TransversalPartitionMate : (∀ n : ℕ, ∀ X : Fin n → Fin n → Fin n, (∀ r c₁ c₂, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X r₁ c = X r₂ c → r₁ = r₂) → ∀ f : Fin n → Fin n → Fin n, (∀ s, Function.Injective (f s)) ∧ (∀ s, Function.Injective (fun r => X r (f s r))) ∧ (∀ r c, ∃! s, f s r = c) → ∃ Y : Fin n → Fin n → Fin n, (∀ r c₁ c₂, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) := by
  intro n X hX f hf
  let Y : Fin n → Fin n → Fin n := fun r c => Classical.choose (hf.2.2 r c).exists
  have cell (r c : Fin n) : f (Y r c) r = c :=
    Classical.choose_spec (hf.2.2 r c).exists
  refine ⟨Y, hX.1, hX.2, ?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    have hc := cell r c₁
    rw [h] at hc
    exact hc.symm.trans (cell r c₂)
  · intro r₁ r₂ c h
    have hc := cell r₁ c
    rw [h] at hc
    exact hf.1 (Y r₂ c) (hc.trans (cell r₂ c).symm)
  · intro r₁ c₁ r₂ c₂ hx hy
    have hc := cell r₁ c₁
    rw [hy] at hc
    have hr : r₁ = r₂ := by
      apply hf.2.1 (Y r₂ c₂)
      change X r₁ (f (Y r₂ c₂) r₁) = X r₂ (f (Y r₂ c₂) r₂)
      rw [hc, cell r₂ c₂]
      exact hx
    subst r₂
    exact ⟨rfl, hX.1 r₁ c₁ c₂ hx⟩
