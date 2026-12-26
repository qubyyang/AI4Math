import Mathlib.Algebra.Group.Conj
import Mathlib.SetTheory.Cardinal.Finite

theorem Conjectures.PaperProblems.MarkelDistinctInvertingSquare : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, ∃ c : G, c * z * c⁻¹ = z⁻¹ ∧ (c * z) ^ 2 = c ^ 2 ∧ (c * z⁻¹) ^ 2 = c ^ 2 ∧ c⁻¹ * z * c = z⁻¹ ∧ (z ≠ z⁻¹ → c * z ≠ z * c)) := by
  intro G _ _ hdistinct z
  have inv_mem {x y : G} (hx : x ∈ (ConjClasses.mk y).carrier) :
      x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      isConj_iff] at hx ⊢
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, conj_inv.symm.trans (congrArg Inv.inv hg)⟩
  let e : (ConjClasses.mk z).carrier ≃ (ConjClasses.mk z⁻¹).carrier :=
    { toFun := fun x => ⟨x.val⁻¹, inv_mem x.property⟩
      invFun := fun x => ⟨x.val⁻¹, by simpa only [inv_inv] using inv_mem x.property⟩
      left_inv := fun x => Subtype.ext (inv_inv x.val)
      right_inv := fun x => Subtype.ext (inv_inv x.val) }
  have heq := hdistinct (ConjClasses.mk z) (ConjClasses.mk z⁻¹) (Nat.card_congr e)
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
  have h₁ : c * z = z⁻¹ * c := mul_inv_eq_iff_eq_mul.mp hc
  have h₂ : c * z⁻¹ = z * c := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← conj_inv, hc, inv_inv]
  refine ⟨c, hc, ?_, ?_, ?_, ?_⟩
  · rw [pow_two, pow_two, mul_assoc c z (c * z), ← mul_assoc z c z,
      ← h₂, mul_assoc c z⁻¹ z, inv_mul_cancel, mul_one]
  · rw [pow_two, pow_two, mul_assoc c z⁻¹ (c * z⁻¹), ← mul_assoc z⁻¹ c z⁻¹,
      ← h₁, mul_assoc c z z⁻¹, mul_inv_cancel, mul_one]
  · rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    exact h₂.symm
  · intro hz hcomm
    exact hz (mul_right_cancel (hcomm.symm.trans h₁))
