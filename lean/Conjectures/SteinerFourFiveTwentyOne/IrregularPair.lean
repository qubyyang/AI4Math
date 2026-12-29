import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.IrregularPair : (by
    classical
    exact
      ∀ X : Finset (Fin 21), X.card = 19 →
        ∀ P : Finset (Finset (Fin 21)), P.card = 684 →
          (∀ B ∈ P, B ⊆ X ∧ B.card = 5) →
          (∃ e ∈ X.powersetCard 2, (P.filter (fun B => e ⊆ B)).card ≠ 40) →
          ∃ T ∈ X.powersetCard 3, (P.filter (fun B => T ⊆ B)).card ≤ 6) := by
  classical
  intro X hX P hP blocks irregular
  let deg := fun e : Finset (Fin 21) => (P.filter (fun B => e ⊆ B)).card
  have total : (∑ e ∈ X.powersetCard 2, deg e) = 6840 := by
    calc
      _ = ∑ B ∈ P, ((X.powersetCard 2).filter (fun e => e ⊆ B)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := X.powersetCard 2) (t := P) (fun e B => e ⊆ B)
      _ = ∑ _B ∈ P, (10 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro B hB
        obtain ⟨sub, size⟩ := blocks B hB
        have eq : (X.powersetCard 2).filter (fun e => e ⊆ B) = B.powersetCard 2 := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans sub, h.2⟩, h.1⟩⟩
        rw [eq, Finset.card_powersetCard, size]
        decide
      _ = 6840 := by simp [hP]
  have low : ∃ e ∈ X.powersetCard 2, deg e < 40 := by
    by_contra! high
    obtain ⟨a, ha, hne⟩ := irregular
    have strict : (∑ _e ∈ X.powersetCard 2, (40 : ℕ)) <
        ∑ e ∈ X.powersetCard 2, deg e :=
      Finset.sum_lt_sum high ⟨a, ha, lt_of_le_of_ne (high a ha) (Ne.symm hne)⟩
    rw [total, Finset.sum_const, Finset.card_powersetCard, hX] at strict
    exact (by decide : ¬ ((19 : ℕ).choose 2 • (40 : ℕ) < 6840)) strict
  obtain ⟨e, he, small⟩ := low
  obtain ⟨sub, size⟩ := Finset.mem_powersetCard.mp he
  let Q := P.filter (fun B => e ⊆ B)
  change Q.card < 40 at small
  by_contra! high
  have bound : (X \ e).card • (7 : ℕ) ≤ Q.card • (3 : ℕ) := by
    apply Finset.card_nsmul_le_card_nsmul (s := X \ e) (t := Q)
      (fun x B => x ∈ B)
    · intro x hx
      obtain ⟨hxX, hxe⟩ := Finset.mem_sdiff.mp hx
      have ht : insert x e ∈ X.powersetCard 3 :=
        Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hxX sub, by rw [Finset.card_insert_of_notMem hxe, size]⟩
      have h := high (insert x e) ht
      unfold Finset.bipartiteAbove
      refine le_trans (Nat.succ_le_of_lt h) (Finset.card_le_card ?_)
      intro B hB
      obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hB
      obtain ⟨hxb, heb⟩ := Finset.insert_subset_iff.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, heb⟩, hxb⟩
    · intro B hB
      obtain ⟨hp, heb⟩ := Finset.mem_filter.mp hB
      have hc : (B \ e).card = 3 := by
        rw [Finset.card_sdiff_of_subset heb, (blocks B hp).2, size]
      unfold Finset.bipartiteBelow
      rw [← hc]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxe, hxb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxb, (Finset.mem_sdiff.mp hxe).2⟩
  rw [Finset.card_sdiff_of_subset sub, hX, size, smul_eq_mul, smul_eq_mul] at bound
  omega
