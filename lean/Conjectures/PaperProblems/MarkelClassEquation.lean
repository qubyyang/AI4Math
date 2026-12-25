import Mathlib.GroupTheory.ClassEquation

theorem Conjectures.PaperProblems.MarkelClassEquation : (∀ (G : Type) [Group G] [Fintype G] [Fintype (ConjClasses G)], Nat.card G = ∑ c : ConjClasses G, Nat.card c.carrier) := by
  intro G _ _ _
  simpa only [finsum_eq_sum_of_fintype, Nat.card_coe_set_eq] using
    (Group.sum_card_conj_classes_eq_card G).symm
