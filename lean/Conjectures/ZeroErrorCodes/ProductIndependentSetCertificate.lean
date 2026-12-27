import Mathlib

theorem Conjectures.ZeroErrorCodes.ProductIndependentSetCertificate : (∀ (α β : Type) [DecidableEq α] [DecidableEq β] (R : α → α → Prop) (S : β → β → Prop) (K : Finset α) (L : Finset β), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) → (∀ c ∈ L, ∀ d ∈ L, c ≠ d → ¬ S c d) → (K ×ˢ L).card = K.card * L.card ∧ (∀ p ∈ K ×ˢ L, ∀ q ∈ K ×ˢ L, p ≠ q → ¬ ((p.1 = q.1 ∨ R p.1 q.1) ∧ (p.2 = q.2 ∨ S p.2 q.2))) ∧ (K ×ˢ L).image Prod.fst ⊆ K ∧ (K ×ˢ L).image Prod.snd ⊆ L ∧ ∀ a ∈ K, ∀ c ∈ L, (a, c) ∈ K ×ˢ L) := by
  intro α β _ _ R S K L hK hL
  refine ⟨Finset.card_product K L, ?_, Finset.subset_product_image_fst,
    Finset.subset_product_image_snd, fun a ha c hc => Finset.mem_product.mpr ⟨ha, hc⟩⟩
  intro p hp q hq hpq ⟨h1, h2⟩
  have hp' := Finset.mem_product.mp hp
  have hq' := Finset.mem_product.mp hq
  by_cases h1eq : p.1 = q.1
  · by_cases h2eq : p.2 = q.2
    · exact hpq (Prod.ext h1eq h2eq)
    · rcases h2 with h2 | h2
      · exact h2eq h2
      · exact hL p.2 hp'.2 q.2 hq'.2 h2eq h2
  · rcases h1 with h1 | h1
    · exact h1eq h1
    · exact hK p.1 hp'.1 q.1 hq'.1 h1eq h1
