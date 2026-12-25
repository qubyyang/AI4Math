import Mathlib.Data.Fintype.Card

theorem Conjectures.MolsTen.NoOrthogonalPairOrderTwo : (∀ (ι : Type) [Fintype ι], Fintype.card ι = 2 → ∀ X Y : ι → ι → ι, (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) → ¬ (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) := by
  classical
  intro ι inst hcard X Y hXr hXc hYr hYc horth
  change (Finset.univ : Finset ι).card = 2 at hcard
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp hcard
  have cases₂ (z : ι) : z = a ∨ z = b := by
    have hz := Finset.mem_univ z
    rw [huniv] at hz
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
  have diag (Z : ι → ι → ι)
      (hr : ∀ r c d, Z r c = Z r d → c = d)
      (hc : ∀ r s c, Z r c = Z s c → r = s) : Z a a = Z b b := by
    have h₁ : Z a a ≠ Z a b := fun h => hab (hr a a b h)
    have h₂ : Z b b ≠ Z a b := fun h => hab (hc a b b h.symm)
    rcases cases₂ (Z a b) with ha | hb
    · exact ((cases₂ (Z a a)).resolve_left (fun h => h₁ (h.trans ha.symm))).trans
        ((cases₂ (Z b b)).resolve_left (fun h => h₂ (h.trans ha.symm))).symm
    · exact ((cases₂ (Z a a)).resolve_right (fun h => h₁ (h.trans hb.symm))).trans
        ((cases₂ (Z b b)).resolve_right (fun h => h₂ (h.trans hb.symm))).symm
  exact hab (horth a a b b (diag X hXr hXc) (diag Y hYr hYc)).1
