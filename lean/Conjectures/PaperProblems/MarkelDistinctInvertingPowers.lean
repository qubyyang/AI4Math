import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Finite

theorem Conjectures.PaperProblems.MarkelDistinctInvertingPowers : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, ∃ c : G, (∀ n : ℕ, c * z ^ n * c⁻¹ = (z ^ n)⁻¹) ∧ c⁻¹ * z * c = z⁻¹) := by
  intro G _ _ distinct z
  have inv_mem (x y : G) (h : x ∈ (ConjClasses.mk y).carrier) :
      x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h ⊢
    obtain ⟨g, hg⟩ := h
    exact ⟨g, by rw [← conj_inv, hg]⟩
  let e : (ConjClasses.mk z).carrier ≃ (ConjClasses.mk z⁻¹).carrier :=
    { toFun := fun x => ⟨x.val⁻¹, inv_mem x.val z x.property⟩
      invFun := fun x => ⟨x.val⁻¹, by
        simpa only [inv_inv] using inv_mem x.val z⁻¹ x.property⟩
      left_inv := fun x => Subtype.ext (inv_inv x.val)
      right_inv := fun x => Subtype.ext (inv_inv x.val) }
  have h := distinct (ConjClasses.mk z) (ConjClasses.mk z⁻¹) (Nat.card_congr e)
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  refine ⟨c, ?_, ?_⟩
  · intro n
    rw [← conj_pow, hc, inv_pow]
  · calc
      c⁻¹ * z * c = c⁻¹ * (c * z⁻¹ * c⁻¹) * c := by rw [← conj_inv, hc, inv_inv]
      _ = z⁻¹ := by simp [mul_assoc]
