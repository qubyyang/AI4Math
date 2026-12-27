import Mathlib

theorem Conjectures.MatmulRank.RestrictionBilinearCertificate : (∀ (R : Type) [CommRing R] (ι κ μ ι' κ' μ' ρ : Type) [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ'] [Fintype ρ] (U : ρ → ι → κ → R) (V : ρ → κ → μ → R) (W : ρ → ι → μ → R) (f : ι' → ι) (g : κ' → κ) (h : μ' → μ), Function.Injective f → Function.Injective g → Function.Injective h → (∀ (i i' : ι) (j j' : κ) (k k' : μ), (∑ q : ρ, U q i j * V q j' k * W q i' k') = if i = i' ∧ j = j' ∧ k = k' then 1 else 0) → ∃ (U' : ρ → ι' → κ' → R) (V' : ρ → κ' → μ' → R) (W' : ρ → ι' → μ' → R), ∀ (a a' : ι') (b b' : κ') (c c' : μ'), (∑ q : ρ, U' q a b * V' q b' c * W' q a' c') = if a = a' ∧ b = b' ∧ c = c' then 1 else 0) := by
  intro R _ ι κ μ ι' κ' μ' ρ _ _ _ _ _ _ _ U V W f g h hf hg hh hcert
  refine ⟨fun q a b => U q (f a) (g b), fun q b c => V q (g b) (h c), fun q a c => W q (f a) (h c), ?_⟩
  intro a a' b b' c c'
  rw [hcert (f a) (f a') (g b) (g b') (h c) (h c')]
  simp [hf.eq_iff, hg.eq_iff, hh.eq_iff]
