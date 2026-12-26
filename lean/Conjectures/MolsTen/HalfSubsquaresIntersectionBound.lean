import Mathlib.Data.Fintype.Card

theorem Conjectures.MolsTen.HalfSubsquaresIntersectionBound : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (A B : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r ∈ A, ∀ c ∈ A, X r c ∈ A) → (∀ r ∈ B, ∀ c ∈ B, X r c ∈ B) → 2 * A.card = Fintype.card ι → 2 * B.card = Fintype.card ι → A = B ∨ 4 * (A ∩ B).card ≤ Fintype.card ι) := by
  intro ι _ _ X A B hrow hcol hA hB sizeA sizeB
  by_cases hab : A ⊆ B
  · exact Or.inl (Finset.eq_of_subset_of_card_le hab (by omega))
  right
  obtain ⟨r, hr, hrB⟩ := Finset.not_subset.mp hab
  have bound : (A ∩ B).card ≤ (A \ (A ∩ B)).card := by
    apply Finset.card_le_card_of_injOn (X r)
    · intro c hc
      obtain ⟨hcA, hcB⟩ := Finset.mem_inter.mp hc
      refine Finset.mem_sdiff.mpr ⟨hA r hr c hcA, ?_⟩
      intro hout
      have col : B.image (fun s => X s c) = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
          exact hB s hs c hcB
        · rw [Finset.card_image_of_injective B (fun s t h => hcol s t c h)]
      have him : X r c ∈ B.image (fun s => X s c) := by
        rw [col]
        exact (Finset.mem_inter.mp hout).2
      obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp him
      exact hrB (hcol s r c heq ▸ hs)
    · intro c _ d _ h
      exact hrow r c d h
  have sub : A ∩ B ⊆ A := fun _ h => (Finset.mem_inter.mp h).1
  rw [Finset.card_sdiff_of_subset sub] at bound
  omega
