import Mathlib.Algebra.Group.Conj
import Mathlib.SetTheory.Cardinal.Finite

theorem Conjectures.PaperProblems.MarkelClassSizeBounds : (∀ (G : Type) [Group G] [Fintype G] (c : ConjClasses G), 0 < Nat.card c.carrier ∧ Nat.card c.carrier ≤ Nat.card G) := by
  intro G _ _ c
  obtain ⟨g, hg⟩ := ConjClasses.exists_rep c
  haveI : Nonempty c.carrier := ⟨⟨g, ConjClasses.mem_carrier_iff_mk_eq.mpr hg⟩⟩
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective Subtype.val Subtype.val_injective⟩
