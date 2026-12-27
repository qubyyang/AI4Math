import Mathlib

/-- The correction at one layer of the central series of the unipotent radical
in volume II, V5, line 106. The discrepancy of the chosen lift `u` takes values
in `K`, so the cocycle hypothesis on that layer supplies a correction `k`.

Manuscript: https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L336 -/
theorem Conjectures.GeneralizedRamanujan.TorsorLayerCorrection : (by
  classical
  exact ∀ (G U : Type) [Group G] [Group U] (σ : G →* MulAut U) (K : Subgroup U) (c : G → U) (u : U), (∀ g k, k ∈ K → σ g k ∈ K) → (∀ g h, c (g*h) = c g * σ g (c h)) → (∀ g, u⁻¹ * c g * σ g u ∈ K) → (∀ b : G → U, (∀ g, b g ∈ K) → (∀ g h, b (g*h) = b g * σ g (b h)) → ∃ k ∈ K, ∀ g, b g * σ g k = k) → ∃ k ∈ K, ∀ g, c g * σ g (u*k) = u*k) := by
  intro G U _ _ σ K c u _ hCocycle hDiscrepancy hLayer
  let b : G → U := fun g => u⁻¹ * c g * σ g u
  have hAction (g h : G) (x : U) : σ (g * h) x = σ g (σ h x) := by
    rw [map_mul, MulAut.mul_apply]
  have hCorrected : ∀ g h, b (g * h) = b g * σ g (b h) := by
    intro g h
    dsimp only [b]
    rw [hCocycle g h, hAction g h u]
    simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  obtain ⟨k, hk, hFixed⟩ := hLayer b hDiscrepancy hCorrected
  refine ⟨k, hk, ?_⟩
  intro g
  calc
    c g * σ g (u * k) = u * (b g * σ g k) := by
      simp only [b, map_mul, mul_assoc, mul_inv_cancel_left]
    _ = u * k := by rw [hFixed g]
