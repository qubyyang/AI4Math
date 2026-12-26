import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Subgroup.Centralizer

theorem Conjectures.PaperProblems.MarkelDistinctExistsProperNontrivialSubgroup : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H : Subgroup G, H ≠ ⊥ ∧ H ≠ ⊤) := by
  intro G _ _ hdistinct
  rintro ⟨z, hz⟩
  refine ⟨Subgroup.centralizer {z}, ?_, ?_⟩
  · intro hbot
    have hmem : z ∈ Subgroup.centralizer {z} :=
      Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl z)
    rw [hbot] at hmem
    exact hz (Subgroup.mem_bot.mp hmem)
  · intro htop
    have hclass : (ConjClasses.mk z).carrier = {z} := by
      apply Set.ext
      intro x
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        Set.mem_singleton_iff]
      constructor
      · intro hx
        obtain ⟨g, hg⟩ := isConj_iff.mp hx.symm
        have hmem : g ∈ Subgroup.centralizer {z} := by
          rw [htop]
          exact Subgroup.mem_top g
        have hcomm : g * z = z * g := Subgroup.mem_centralizer_singleton_iff.mp hmem
        exact mul_right_cancel ((mul_inv_eq_iff_eq_mul.mp hg).symm.trans hcomm)
      · rintro rfl
        exact IsConj.refl _
    have hone : (ConjClasses.mk (1 : G)).carrier = {1} := by
      apply Set.ext
      intro x
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_one_left, Set.mem_singleton_iff]
    apply hz
    apply isConj_one_left.mp
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    apply hdistinct
    rw [hclass, hone, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_singleton, Set.ncard_singleton]
