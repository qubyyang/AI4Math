import Mathlib.Algebra.Group.Subgroup.Finite

theorem Conjectures.Goldbach.SynthKneserStabilizerExceptionalSetSandwich : (letI := Classical.propDecidable;
∀ {G : Type} [AddCommGroup G] [Fintype G] (A B : Finset G) (H : AddSubgroup G), let S : Finset G := A.biUnion (fun a => B.image (fun b => a + b)); (∀ h ∈ H, ∀ s ∈ S, h + s ∈ S) → A.card + B.card ≤ S.card + Fintype.card H → S = Finset.univ ∨ (Fintype.card H ≤ (Finset.univ \ S).card ∧ (Finset.univ \ S).card + (A.card + B.card) ≤ Fintype.card G + Fintype.card H ∧ A.card + B.card ≤ Fintype.card G)) := by
  intro G _ _ A B H S hStable hKneser
  let _ := Classical.propDecidable
  by_cases hS : S = Finset.univ
  · exact Or.inl hS
  right
  obtain ⟨x, hx⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hS)
  have hLower : Fintype.card H ≤ (Finset.univ \ S).card := by
    change (Finset.univ : Finset H).card ≤ (Finset.univ \ S).card
    refine Finset.card_le_card_of_injOn (fun h : H => (h : G) + x) ?_ ?_
    · intro h _
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hs
      have h := hStable (-(h : G)) (H.neg_mem h.property) ((h : G) + x) hs
      exact hx (by simpa using h)
    · intro h₁ _ h₂ _ heq
      exact Subtype.ext (add_right_cancel heq)
  have hTotal : (Finset.univ \ S).card + S.card = Fintype.card G :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hUpper := Nat.add_le_add_left hKneser (Finset.univ \ S).card
  rw [← Nat.add_assoc (Finset.univ \ S).card S.card (Fintype.card H), hTotal] at hUpper
  refine ⟨hLower, hUpper, Nat.le_of_add_le_add_left (a := Fintype.card H) ?_⟩
  calc
    Fintype.card H + (A.card + B.card) ≤ (Finset.univ \ S).card + (A.card + B.card) :=
      Nat.add_le_add_right hLower _
    _ ≤ Fintype.card G + Fintype.card H := hUpper
    _ = Fintype.card H + Fintype.card G := Nat.add_comm _ _
