import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundOrderMulClassSizeDvdCard : ((∀ (G : Type) [Group G] [Fintype G] (z : G), orderOf z * Nat.card (ConjClasses.mk z).carrier ∣ Nat.card G)) := by
  intro G _ _ z
  classical
  have h_orb : (ConjClasses.mk z).carrier = MulAction.orbit (ConjAct G) z := by
    ext x
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      MulAction.mem_orbit_iff, ConjAct.smul_def]
    constructor
    · rintro h
      obtain ⟨g, rfl⟩ := isConj_iff.mp h.symm
      exact ⟨ConjAct.toConjAct g, by simp⟩
    · rintro ⟨g, rfl⟩
      exact (isConj_iff.mpr ⟨ConjAct.ofConjAct g, by simp⟩).symm
  have h_os : Nat.card (MulAction.orbit (ConjAct G) z) *
      Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card G := by
    have := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) z
    simpa [Nat.card_eq_fintype_card] using this
  have h_mem : ConjAct.toConjAct z ∈ MulAction.stabilizer (ConjAct G) z := by
    simp [MulAction.mem_stabilizer_iff, ConjAct.smul_def]
  have h_le : Subgroup.zpowers (ConjAct.toConjAct z) ≤ MulAction.stabilizer (ConjAct G) z :=
    Subgroup.zpowers_le.mpr h_mem
  have h_dvd : orderOf z ∣ Nat.card (MulAction.stabilizer (ConjAct G) z) := by
    have h1 : Nat.card (Subgroup.zpowers (ConjAct.toConjAct z)) ∣
        Nat.card (MulAction.stabilizer (ConjAct G) z) := Subgroup.card_dvd_of_le h_le
    have h_ord : orderOf (ConjAct.toConjAct z) = orderOf z := ConjAct.toConjAct.orderOf_eq z
    rwa [Nat.card_zpowers, h_ord] at h1
  rw [← h_os, h_orb, mul_comm]
  exact mul_dvd_mul_left _ h_dvd
