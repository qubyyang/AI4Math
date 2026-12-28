import Mathlib

theorem Conjectures.ArxivProblems.EvenBandBlockingPairCountingSkeleton : ((∀ B : ℕ, ∀ E L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ f : ℕ → ℕ → ℕ, E ⊆ Finset.Icc 2 B → (∀ ℓ ∈ L, 0 < m ℓ) → (E ×ˢ E).card ≤ ((E ×ˢ E).filter (fun p => ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card + ∑ ℓ ∈ L, m ℓ * (B / m ℓ + 1) ^ 2) ∧ (∀ B : ℕ, ∀ E L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ f : ℕ → ℕ → ℕ, E ⊆ Finset.Icc 2 B → (∀ ℓ ∈ L, 0 < m ℓ) → (∑ ℓ ∈ L, m ℓ * (B / m ℓ + 1) ^ 2) < (E ×ˢ E).card → ∃ p ∈ E ×ˢ E, ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))) := by
  have h1 : ∀ B : ℕ, ∀ E L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ f : ℕ → ℕ → ℕ,
      E ⊆ Finset.Icc 2 B → (∀ ℓ ∈ L, 0 < m ℓ) →
      (E ×ˢ E).card ≤ ((E ×ˢ E).filter (fun p => ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card + ∑ ℓ ∈ L, m ℓ * (B / m ℓ + 1) ^ 2 := by
    intro B E L m f hE hm
    have hpart := Finset.card_filter_add_card_filter_not (s := E ×ˢ E) (p := fun p => ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))
    rw [← hpart]
    apply Nat.add_le_add_left
    have hsub : (E ×ˢ E).filter (fun p => ¬ ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ)) ⊆
        L.biUnion (fun ℓ => (E ×ˢ E).filter (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_biUnion, not_forall, not_not] at hp ⊢
      rcases hp with ⟨hpE, ℓ, hℓ, heq⟩
      exact ⟨ℓ, hℓ, hpE, heq⟩
    calc ((E ×ˢ E).filter (fun p => ¬ ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card
        ≤ (L.biUnion (fun ℓ => (E ×ˢ E).filter (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ)))).card := Finset.card_le_card hsub
      _ ≤ ∑ ℓ ∈ L, ((E ×ˢ E).filter (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ))).card := Finset.card_biUnion_le
      _ ≤ ∑ ℓ ∈ L, m ℓ * (B / m ℓ + 1) ^ 2 := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        have hM : 0 < m ℓ := hm ℓ hℓ
        have hcard_cls : ∀ r : ℕ, (E.filter (fun x => x % m ℓ = r)).card ≤ B / m ℓ + 1 := by
          intro r
          have hsub_cls : E.filter (fun x => x % m ℓ = r) ⊆ (Finset.range (B / m ℓ + 1)).image (fun q => m ℓ * q + r) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx ⊢
            refine ⟨x / m ℓ, ?_, ?_⟩
            · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (hE hx.1)).2)
            · rw [← hx.2]
              exact Nat.div_add_mod x (m ℓ)
          calc (E.filter (fun x => x % m ℓ = r)).card
              ≤ ((Finset.range (B / m ℓ + 1)).image (fun q => m ℓ * q + r)).card := Finset.card_le_card hsub_cls
            _ ≤ (Finset.range (B / m ℓ + 1)).card := Finset.card_image_le
            _ = B / m ℓ + 1 := Finset.card_range _
        have hsub_ℓ : (E ×ˢ E).filter (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ)) ⊆
            (Finset.range (m ℓ)).biUnion (fun r => (E.filter (fun x => x % m ℓ = r)) ×ˢ (E.filter (fun y => y % m ℓ = f ℓ r))) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_range] at hp ⊢
          exact ⟨p.1 % m ℓ, Nat.mod_lt _ hM, ⟨hp.1.1, rfl⟩, ⟨hp.1.2, hp.2⟩⟩
        calc ((E ×ˢ E).filter (fun p => p.2 % m ℓ = f ℓ (p.1 % m ℓ))).card
            ≤ ((Finset.range (m ℓ)).biUnion (fun r => (E.filter (fun x => x % m ℓ = r)) ×ˢ (E.filter (fun y => y % m ℓ = f ℓ r)))).card := Finset.card_le_card hsub_ℓ
          _ ≤ ∑ r ∈ Finset.range (m ℓ), ((E.filter (fun x => x % m ℓ = r)) ×ˢ (E.filter (fun y => y % m ℓ = f ℓ r))).card := Finset.card_biUnion_le
          _ = ∑ r ∈ Finset.range (m ℓ), (E.filter (fun x => x % m ℓ = r)).card * (E.filter (fun y => y % m ℓ = f ℓ r)).card := by
              simp only [Finset.card_product]
          _ ≤ ∑ r ∈ Finset.range (m ℓ), (B / m ℓ + 1) * (B / m ℓ + 1) := by
              apply Finset.sum_le_sum
              intro r _
              exact Nat.mul_le_mul (hcard_cls r) (hcard_cls (f ℓ r))
          _ = m ℓ * (B / m ℓ + 1) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, sq]
  refine ⟨h1, ?_⟩
  intro B E L m f hE hm hlt
  have hle := h1 B E L m f hE hm
  have hpos : 0 < ((E ×ˢ E).filter (fun p => ∀ ℓ ∈ L, p.2 % m ℓ ≠ f ℓ (p.1 % m ℓ))).card := by
    omega
  rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
  simp only [Finset.mem_filter] at hp
  exact ⟨p, hp.1, hp.2⟩
