import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Group

theorem Conjectures.PaperProblems.MarkelDistinctNonidentityCountOddGeFive : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {x : G // x ≠ 1}) ∧ 5 ≤ Nat.card {x : G // x ≠ 1}) := by
  classical
  intro G _ _ _ distinct
  have singleton_class (z : G) (hz : z ∈ Subgroup.center G) :
      Nat.card (ConjClasses.mk z).carrier = 1 := by
    have hcarrier : (ConjClasses.mk z).carrier = {z} := by
      ext y
      simp only [ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
      constructor
      · intro h
        obtain ⟨c, hc⟩ := isConj_iff.mp h.symm
        simpa [Subgroup.mem_center_iff.mp hz c, mul_assoc] using hc.symm
      · rintro rfl
        exact IsConj.refl _
    rw [hcarrier, Nat.card_coe_set_eq, Set.ncard_singleton]
  have conjugate_inv (x : G) : IsConj x x⁻¹ := by
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    apply distinct
    apply Nat.card_congr
    refine (Equiv.inv G).subtypeEquiv ?_
    intro y
    change y ∈ (ConjClasses.mk x).carrier ↔ y⁻¹ ∈ (ConjClasses.mk x⁻¹).carrier
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      exact isConj_iff.mpr ⟨c, by rw [← conj_inv, hc]⟩
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      refine isConj_iff.mpr ⟨c, ?_⟩
      simpa only [conj_inv, inv_inv] using congrArg (fun a : G => a⁻¹) hc
  have even_card : Nat.card G % 2 = 0 := by
    by_contra hn
    have hodd : Odd (Nat.card G) := Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd.exists_bit1
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨c, hc⟩ := isConj_iff.mp (conjugate_inv x)
    have hinv : c * x⁻¹ * c⁻¹ = x := by
      simpa only [conj_inv, inv_inv] using congrArg (fun a : G => a⁻¹) hc
    have hsq : c ^ 2 * x * (c ^ 2)⁻¹ = x := calc
      _ = c * (c * x * c⁻¹) * c⁻¹ := by
        simp only [pow_two, mul_inv_rev, mul_assoc]
      _ = x := by rw [hc, hinv]
    have hcomm : Commute (c ^ 2) x := mul_inv_eq_iff_eq_mul.mp hsq
    have hp : c ^ (2 * k) = c⁻¹ := by
      apply eq_inv_iff_mul_eq_one.mpr
      rw [← pow_succ, ← hk]
      exact pow_card_eq_one'
    have hcomm' : Commute c⁻¹ x := by
      simpa only [← pow_mul, hp] using hcomm.pow_left k
    have heq : x = x⁻¹ :=
      (mul_inv_eq_iff_eq_mul.mpr (Commute.inv_left_iff.mp hcomm').eq).symm.trans hc
    have hx2 : x ^ 2 = 1 := calc
      _ = x * x := pow_two x
      _ = x * x⁻¹ := congrArg (fun y : G => x * y) heq
      _ = 1 := mul_inv_cancel x
    have hd := (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hx2)
    rcases hd with h1 | h2
    · exact hx (orderOf_eq_one_iff.mp h1)
    · have ho := hodd.of_dvd_nat (orderOf_dvd_natCard x)
      rw [h2] at ho
      exact (by decide : ¬Odd (2 : ℕ)) ho
  have hgt : 1 < Nat.card G := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hlarge : 6 ≤ Nat.card G := by
    by_contra hn
    have hd : Nat.card G ∣ 2 ^ 2 := by
      have hc : Nat.card G = 2 ∨ Nat.card G = 4 := by omega
      rcases hc with h | h <;> rw [h] <;> decide
    have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcenter : Nontrivial (Subgroup.center G) :=
      (IsPGroup.of_card_dvd_pow hd).center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center G)
    have hzcard := singleton_class (z : G) z.property
    have honecard := singleton_class 1 (Subgroup.center G).one_mem
    have heq := distinct _ _ (hzcard.trans honecard.symm)
    exact hz (Subtype.ext (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)))
  have hcount : Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun x : G => x = 1), Fintype.card_subtype_eq]
  rw [hcount, Nat.odd_iff]
  omega
