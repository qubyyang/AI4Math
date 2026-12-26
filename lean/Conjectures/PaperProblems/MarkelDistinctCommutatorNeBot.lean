import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Commutator.Basic

theorem Conjectures.PaperProblems.MarkelDistinctCommutatorNeBot : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≠ ⊥) := by
  intro G _ _ distinct hex hbot
  obtain ⟨z, hz⟩ := hex
  have hcenter := (commutator_eq_bot_iff_center_eq_top G).mp hbot
  have hmk (x y : G) : ConjClasses.mk x = ConjClasses.mk y ↔ x = y := by
    refine ⟨fun h => ?_, fun h => congrArg ConjClasses.mk h⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    have hx : x ∈ Subgroup.center G := by rw [hcenter]; exact Subgroup.mem_top x
    rwa [Subgroup.mem_center_iff.mp hx g, mul_inv_cancel_right] at hg
  have hcard (x : G) : Nat.card (ConjClasses.mk x).carrier = 1 := by
    have hcarrier : (ConjClasses.mk x).carrier = {x} := by
      apply Set.ext
      intro y
      rw [ConjClasses.mem_carrier_iff_mk_eq, hmk, Set.mem_singleton_iff]
    rw [Nat.card_coe_set_eq, hcarrier, Set.ncard_singleton]
  exact hz ((hmk z 1).mp (distinct _ _ ((hcard z).trans (hcard 1).symm)))
