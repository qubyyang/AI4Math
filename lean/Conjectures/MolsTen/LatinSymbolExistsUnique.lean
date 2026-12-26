import Mathlib.Data.Fintype.EquivFin

theorem Conjectures.MolsTen.LatinSymbolExistsUnique : (∀ (ι : Type) [Fintype ι] (X : ι → ι → ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r s : ι, ∃! c : ι, X r c = s) ∧ (∀ c s : ι, ∃! r : ι, X r c = s)) := by
  intro ι _ X hrow hcol
  have uniquePreimage (f : ι → ι) (hf : Function.Injective f) (s : ι) :
      ∃! x : ι, f x = s := by
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf s
    exact ⟨x, hx, fun y hy => hf (hy.trans hx.symm)⟩
  constructor
  · intro r s
    exact uniquePreimage (X r) (fun {a b} h => hrow r a b h) s
  · intro c s
    exact uniquePreimage (fun r => X r c) (fun {a b} h => hcol a b c h) s
