import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.Index

theorem Conjectures.PaperProblems.MarkelDistinctClassCountGeThree : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 3 ≤ Nat.card (ConjClasses G)) := by
  classical
  intro G _ _ hdistinct hex
  obtain ⟨z, hz⟩ := hex
  have hne : ConjClasses.mk z ≠ ConjClasses.mk (1 : G) := by
    rwa [Ne, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
  have hone : (ConjClasses.mk (1 : G)).carrier = {1} := by
    ext x
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      isConj_one_left, Set.mem_singleton_iff]
  rw [Nat.card_eq_fintype_card]
  by_contra hsmall
  have hall : ({ConjClasses.mk z, ConjClasses.mk (1 : G)} : Finset (ConjClasses G)) =
      Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Finset.card_pair_eq_two_iff.mpr hne]
    omega
  have hsum := Group.sum_card_conj_classes_eq_card G
  rw [finsum_eq_sum_of_fintype, ← hall, Finset.sum_pair hne, hone, Set.ncard_singleton] at hsum
  have hdvd : (ConjClasses.mk z).carrier.ncard ∣ Nat.card G := by
    change (conjugatesOf z).ncard ∣ Nat.card G
    rw [← Subgroup.index_centralizer_eq_ncard]
    exact Subgroup.index_dvd_card _
  rw [← hsum, ← Nat.dvd_add_iff_right (dvd_refl _)] at hdvd
  apply hne
  apply hdistinct
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hone, Set.ncard_singleton]
  exact Nat.eq_one_of_dvd_one hdvd
