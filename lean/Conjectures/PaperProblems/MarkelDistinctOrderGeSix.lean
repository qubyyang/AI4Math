import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.Set.Card

theorem Conjectures.PaperProblems.MarkelDistinctOrderGeSix : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 6 ≤ Nat.card G) := by
  intro G _ _ hdistinct hex
  obtain ⟨z, hz⟩ := hex
  have hsize : 1 < Nat.card G :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨z, 1, hz⟩⟩
  by_contra hsmall
  have hc : IsMulCommutative G := by
    by_cases hfour : Nat.card G = 4
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hfour
    have hp : (Nat.card G).Prime := by
      have cases' : Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 5 := by omega
      rcases cases' with h | h | h
      · rw [h]
        exact Nat.prime_two
      · rw [h]
        exact Nat.prime_three
      · rw [h]
        exact Nat.prime_five
    letI : Fact (Nat.card G).Prime := ⟨hp⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
    exact hcyc.isMulCommutative
  have hinj : Function.Injective (ConjClasses.mk : G → ConjClasses G) := by
    intro x y h
    have hy : y ∈ Subgroup.center G :=
      Subgroup.mem_center_iff.mpr fun g => hc.is_comm.comm g y
    exact (ConjClasses.mk_eq_mk_iff_isConj.mp h).eq_of_right_mem_center hy
  have hcard (x : G) : Nat.card (ConjClasses.mk x).carrier = 1 := by
    have hs : (ConjClasses.mk x).carrier = {x} := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
      exact hinj.eq_iff
    rw [hs]
    exact Set.ncard_singleton x
  exact hz (hinj (hdistinct _ _ ((hcard z).trans (hcard 1).symm)))
