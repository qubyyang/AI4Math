import Mathlib

theorem Conjectures.Goldbach.SieveParityU4BeurlingComplementExclusion : (∀ H : ℕ, ∀ D A : Finset ℕ,
  Even H → 6 ≤ H →
  (∀ p ∈ D, Nat.Prime p ∧ p < H) →
  (∀ a ∈ A, 2 ≤ a ∧ a < H ∧ ¬ Nat.Prime a) →
  D.card = A.card →
  (∀ x ∈ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A), ∀ y ∈ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A), x + y ≠ H) →
  (∀ x ∈ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A),
    2 ≤ x ∧ x < H ∧ 1 ≤ H - x ∧ H - x < H ∧ x + (H - x) = H ∧
    H - x ∉ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A) ∧ x ≠ H - x ∧ 2 * x ≠ H ∧
    (Even x ↔ Even (H - x)) ∧ (Odd x ↔ Odd (H - x))) ∧
  (∀ p : ℕ, Nat.Prime p → 1 < p → p < H → p ∉ D →
    p ∈ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A) ∧ H - p ∉ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A) ∧
    (H - p = 1 ∨
      ((Nat.Prime (H - p) → H - p ∈ D) ∧
       (2 ≤ H - p → ¬ Nat.Prime (H - p) → H - p ∉ A)))) ∧
  (∀ a ∈ A,
    a ∈ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A) ∧ H - a ∉ (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A) ∧
    (H - a = 1 ∨
      ((Nat.Prime (H - a) → H - a ∈ D) ∧
       (2 ≤ H - a → ¬ Nat.Prime (H - a) → H - a ∉ A)))) ∧
  (∀ p ∈ D, 2 ≤ p ∧ p < H ∧ 1 ≤ H - p ∧ H - p < H ∧
    p + (H - p) = H ∧ (p = 2 ∨ Odd p)) ∧
  (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A) ⊆ Finset.Ioo 1 H ∧
  (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A).card =
    ((Finset.Ioo 1 H).filter Nat.Prime \ D).card + A.card ∧
  (((Finset.Ioo 1 H).filter Nat.Prime \ D) ∪ A).card ≤ H - 2) := by
  intro H D A hEven hH hD hA _ hPair
  let P := (Finset.Ioo 1 H).filter Nat.Prime \ D
  let S := P ∪ A
  have hSub : S ⊆ Finset.Ioo 1 H := by
    intro x hx
    rcases Finset.mem_union.mp hx with hp | ha
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
    · obtain ⟨hl, hu, _⟩ := hA x ha
      exact Finset.mem_Ioo.mpr ⟨by omega, hu⟩
  obtain ⟨k, hk⟩ := hEven
  have hComp : ∀ x ∈ S,
      2 ≤ x ∧ x < H ∧ 1 ≤ H - x ∧ H - x < H ∧ x + (H - x) = H ∧
      H - x ∉ S ∧ x ≠ H - x ∧ 2 * x ≠ H ∧
      (Even x ↔ Even (H - x)) ∧ (Odd x ↔ Odd (H - x)) := by
    intro x hx
    obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp (hSub hx)
    have hsum : x + (H - x) = H := by omega
    have hout : H - x ∉ S := fun hy => hPair x hx (H - x) hy hsum
    have hne : 2 * x ≠ H := by
      intro heq
      apply hPair x hx x hx
      omega
    refine ⟨by omega, hu, by omega, by omega, hsum, hout, by omega, hne, ?_, ?_⟩
    · constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨k - j, by omega⟩
    · constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨k - j - 1, by omega⟩
  have hPrimeMem : ∀ p : ℕ, Nat.Prime p → 1 < p → p < H → p ∉ D → p ∈ S := by
    intro p hp hl hu hd
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hl, hu⟩, hp⟩, hd⟩))
  have hDetails : ∀ x ∈ S, H - x ∉ S ∧
      (H - x = 1 ∨
        ((Nat.Prime (H - x) → H - x ∈ D) ∧
         (2 ≤ H - x → ¬ Nat.Prime (H - x) → H - x ∉ A))) := by
    intro x hx
    obtain ⟨_, _, hl, hu, _, hout, _⟩ := hComp x hx
    refine ⟨hout, ?_⟩
    by_cases heq : H - x = 1
    · exact Or.inl heq
    · refine Or.inr ⟨?_, ?_⟩
      · intro hp
        by_contra hd
        exact hout (hPrimeMem (H - x) hp (by omega) hu hd)
      · intro _ _ ha
        exact hout (Finset.mem_union.mpr (Or.inr ha))
  have hInter : P ∩ A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hp, ha⟩ := Finset.mem_inter.mp hx
    exact (hA x ha).2.2 ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
  have hCard : S.card = P.card + A.card := by
    simpa [S, hInter] using Finset.card_inter_add_card_union P A
  have hBound : S.card ≤ H - 2 := by
    have hc := Finset.card_le_card hSub
    rw [Nat.card_Ioo] at hc
    omega
  refine ⟨hComp, ?_, ?_, ?_, hSub, hCard, hBound⟩
  · intro p hp hl hu hd
    have hm := hPrimeMem p hp hl hu hd
    exact ⟨hm, hDetails p hm⟩
  · intro a ha
    have hm : a ∈ S := Finset.mem_union.mpr (Or.inr ha)
    exact ⟨hm, hDetails a hm⟩
  · intro p hp
    obtain ⟨hprime, hu⟩ := hD p hp
    have hl := hprime.two_le
    refine ⟨hl, hu, by omega, by omega, by omega, ?_⟩
    by_cases heq : p = 2
    · exact Or.inl heq
    · exact Or.inr (hprime.odd_iff.mpr (by omega))
