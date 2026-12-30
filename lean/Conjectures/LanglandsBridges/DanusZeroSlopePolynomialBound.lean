import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

theorem Conjectures.LanglandsBridges.DanusZeroSlopePolynomialBound : (by
  classical
  exact
    ∀ (m d C k : ℕ) (S : Finset (Finset (Fin m))) (b : Finset (Fin m) → ℕ),
      (∀ s ∈ S, s.card ≤ d ∧ b s ≤ C * (1+m)^k) →
      (∑ s ∈ S, b s) ≤ C * (1+m)^(k+d)) := by
  classical
  intro m d C k S b h
  let encode (s : ↥S) (i : Fin d) : Option (Fin m) :=
    if hi : i.val < s.val.card then
      some (s.val.equivFin.symm ⟨i.val, hi⟩).val
    else none
  have mem_iff (s : ↥S) (a : Fin m) :
      a ∈ s.val ↔ ∃ i : Fin d, encode s i = some a := by
    constructor
    · intro ha
      obtain ⟨j, hj⟩ := s.val.equivFin.symm.surjective (⟨a, ha⟩ : ↥(s.val))
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (h s.val s.property).1⟩, ?_⟩
      simpa only [encode, dif_pos j.isLt] using
        congrArg (fun x : ↥(s.val) => some x.val) hj
    · rintro ⟨i, hi⟩
      by_cases hlt : i.val < s.val.card
      · have heq : (s.val.equivFin.symm ⟨i.val, hlt⟩).val = a :=
          Option.some.inj (by simpa only [encode, dif_pos hlt] using hi)
        rw [← heq]
        exact (s.val.equivFin.symm ⟨i.val, hlt⟩).property
      · have impossible : (none : Option (Fin m)) = some a := by
          simpa only [encode, dif_neg hlt] using hi
        cases impossible
  have encode_injective : Function.Injective encode := by
    intro s t he
    apply Subtype.ext
    exact Finset.ext fun a => by rw [mem_iff s a, mem_iff t a, he]
  have hcard : S.card ≤ (1 + m) ^ d := by
    simpa only [Fintype.card_coe, Fintype.card_pi_const, Fintype.card_option,
      Fintype.card_fin, Nat.add_comm m 1] using
      Fintype.card_le_of_injective encode encode_injective
  calc
    (∑ s ∈ S, b s) ≤ S.card * (C * (1 + m) ^ k) := by
      simpa only [Nat.nsmul_eq_mul] using
        S.sum_le_card_nsmul b (C * (1 + m) ^ k) (fun s hs => (h s hs).2)
    _ ≤ (1 + m) ^ d * (C * (1 + m) ^ k) := Nat.mul_le_mul_right _ hcard
    _ = C * (1 + m) ^ (k + d) := by
      rw [pow_add, Nat.mul_comm ((1 + m) ^ d) (C * (1 + m) ^ k), Nat.mul_assoc]
