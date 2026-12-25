import Mathlib.GroupTheory.Index

theorem Conjectures.PaperProblems.MarkelClassSizeCentralizerIndex : (∀ (G : Type) [Group G] [Fintype G] (z : G), Nat.card (ConjClasses.mk z).carrier = (Subgroup.centralizer ({z} : Set G)).index) := by
  intro G _ _ z
  exact (Nat.card_coe_set_eq (conjugatesOf z)).trans (Subgroup.index_centralizer_eq_ncard z).symm
