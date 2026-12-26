import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctTwoDvdExponent : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 2 ∣ Monoid.exponent G) := by
  intro G _ _ hdistinct hnontrivial
  obtain ⟨z, hz⟩ := hnontrivial
  have inv_mem {x y : G} (h : x ∈ (ConjClasses.mk y).carrier) :
      x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      isConj_iff] at h ⊢
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [← conj_inv, ha]⟩
  let e : (ConjClasses.mk z).carrier ≃ (ConjClasses.mk z⁻¹).carrier :=
    { toFun := fun x => ⟨x.val⁻¹, inv_mem x.property⟩
      invFun := fun x => ⟨x.val⁻¹, by simpa only [inv_inv] using inv_mem x.property⟩
      left_inv := fun x => Subtype.ext (inv_inv x.val)
      right_inv := fun x => Subtype.ext (inv_inv x.val) }
  have hc := hdistinct (ConjClasses.mk z) (ConjClasses.mk z⁻¹) (Nat.card_congr e)
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hc
  obtain ⟨g, hg⟩ := hc
  rw [mul_inv_eq_iff_eq_mul] at hg
  have hs : (z * g) ^ 2 = g ^ 2 := by
    rw [pow_two, ← mul_assoc, mul_assoc z g z, hg, ← mul_assoc z,
      mul_inv_cancel, one_mul, pow_two]
  by_contra hodd
  have hn : 2 * (Monoid.exponent G / 2 + 1) = Monoid.exponent G + 1 := by omega
  have recover (x : G) : (x ^ 2) ^ (Monoid.exponent G / 2 + 1) = x := by
    rw [← pow_mul, hn, pow_succ, Monoid.pow_exponent_eq_one, one_mul]
  have heq : z * g = 1 * g := by
    calc
      z * g = ((z * g) ^ 2) ^ (Monoid.exponent G / 2 + 1) := (recover _).symm
      _ = g := by rw [hs, recover]
      _ = 1 * g := (one_mul g).symm
  exact hz (mul_right_cancel heq)
