import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctExistsOddPrimeDvd : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G) := by
  intro G _ _ hdistinct hne
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (Nat.card G) with
    ⟨k, hk⟩ | ⟨p, hp, hdvd, hodd⟩
  · obtain ⟨z, hz⟩ := hne
    letI : Nontrivial G := ⟨⟨z, 1, hz⟩⟩
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hG : IsPGroup 2 G := IsPGroup.of_card hk
    letI : Nontrivial (Subgroup.center G) := hG.center_nontrivial
    obtain ⟨x, hx⟩ := exists_ne (1 : Subgroup.center G)
    have hcard (a : Subgroup.center G) :
        Nat.card (ConjClasses.mk (a : G)).carrier = 1 := by
      have hs : (ConjClasses.mk (a : G)).carrier = {(a : G)} := by
        ext y
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
          Set.mem_singleton_iff]
        exact ⟨fun h => h.eq_of_right_mem_center a.property, fun h => h ▸ IsConj.refl _⟩
      rw [hs, Nat.card_coe_set_eq, Set.ncard_singleton]
    have heq := hdistinct _ _ ((hcard x).trans (hcard 1).symm)
    exact (hx (Subtype.ext (isConj_one_left.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp heq)))).elim
  · exact ⟨p, hp, hodd, hdvd⟩
