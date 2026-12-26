import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Card

theorem Conjectures.MolsTen.LatinRectangleHallCondition : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R T : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → R.card < Fintype.card ι → T.card ≤ (Finset.univ.filter (fun s => ∃ c ∈ T, ∀ r ∈ R, X r c ≠ s)).card) := by
  intro ι _ _ X R T hrow hcol hR
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt hR)
  refine Finset.card_mul_le_card_mul (fun c s => ∀ r ∈ R, X r c ≠ s) ?_ ?_
  · intro c hc
    have hinj : Function.Injective (fun r => X r c) :=
      fun r₁ r₂ h => hcol r₁ r₂ c h
    have hcard : (Finset.univ \ R.image (fun r => X r c)).card =
        Fintype.card ι - R.card := by
      rw [Finset.card_univ_sdiff, Finset.card_image_of_injective R hinj]
    rw [← hcard]
    apply Finset.card_le_card
    intro s hs
    have havail : ∀ r ∈ R, X r c ≠ s := by
      intro r hr heq
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_image.mpr ⟨r, hr, heq⟩)
    exact (Finset.mem_bipartiteAbove _).mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, c, hc, havail⟩, havail⟩
  · intro s _
    have hex : ∀ r, ∃ c, X r c = s := by
      intro r
      exact Finite.surjective_of_injective (f := X r) (fun a b h => hrow r a b h) s
    let f : ι → ι := fun r => Classical.choose (hex r)
    have hf (r : ι) : X r (f r) = s := Classical.choose_spec (hex r)
    have hinj : Function.Injective f := by
      intro a b hab
      apply hcol a b (f b)
      rw [← hab, hf, hab, hf]
    have hcard : (Finset.univ \ R.image f).card = Fintype.card ι - R.card := by
      rw [Finset.card_univ_sdiff, Finset.card_image_of_injective R hinj]
    rw [← hcard]
    apply Finset.card_le_card
    intro c hc
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, ?_⟩
    intro hmem
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_bipartiteBelow _ |>.mp hc).2 r hr (hf r)
