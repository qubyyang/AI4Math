import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-- The degree-residue step in C3 of the temperedness manuscript: relative to a
chosen degree in `S`, all degree differences lie in `D`. The residues of `S`
therefore lie in a translate of the finite image of `D` in `V ⧸ P`. -/
theorem Conjectures.GeneralizedRamanujan.DegreeResidues : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] (D P : AddSubgroup V) (S : Set V), P ≤ D → (∀ x ∈ S, ∀ y ∈ S, x-y ∈ D) → ((fun x : V => (x : V ⧸ P)) '' D).Finite → ((fun x : V => (x : V ⧸ P)) '' S).Finite) := by
  classical
  intro V _ D P S _ hdiff hfinite
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := hS
    apply (hfinite.image (fun q : V ⧸ P => q + (a : V ⧸ P))).subset
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨((x - a : V) : V ⧸ P), ⟨x - a, hdiff x hx a ha, rfl⟩, ?_⟩
    change ((x - a : V) : V ⧸ P) + (a : V ⧸ P) = (x : V ⧸ P)
    rw [← QuotientAddGroup.mk_add, sub_add_cancel]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty]
    exact Set.finite_empty
