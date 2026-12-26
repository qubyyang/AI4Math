import Mathlib.Logic.Function.Basic

theorem Conjectures.MolsTen.LawvereFixedPointTheorem : (∀ (α β : Type) (f : α → α → β), Function.Surjective f → ∀ g : β → β, ∃ b, g b = b) := by
  intro α β f hf g
  obtain ⟨a, ha⟩ := hf (fun x => g (f x x))
  exact ⟨f a a, (congrFun ha a).symm⟩
