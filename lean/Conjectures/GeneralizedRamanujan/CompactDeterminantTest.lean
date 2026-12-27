import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-- In the C3 generic temperedness argument, take `f` to be the continuous
compressed determinant. Compactness bounds its norm along all integer powers
of Frobenius. The power identity then forces the determinant to have norm one. -/
theorem Conjectures.GeneralizedRamanujan.CompactDeterminantTest : (by
  classical
  exact ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (W : Type) [Group W] (ρ : W →* H) (F : W) (f : H → ℂ), Continuous f → IsCompact (closure (Set.range ρ)) → (∀ m : ℤ, f (ρ (F^m)) = f (ρ F)^m) → f (ρ F) ≠ 0 → ‖f (ρ F)‖ = 1) := by
  intro H _ _ _ _ W _ ρ F f hf hcompact hpow hne
  have hcont : Continuous (fun x : H => ‖f x‖) := continuous_norm.comp hf
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hcont.continuousOn
  have hbound (m : ℤ) : ‖f (ρ F)‖ ^ m ≤ B := by
    have hmem : ρ (F ^ m) ∈ closure (Set.range ρ) :=
      subset_closure ⟨F ^ m, rfl⟩
    have hle : ‖f (ρ (F ^ m))‖ ≤ B := hB ⟨ρ (F ^ m), hmem, rfl⟩
    rwa [hpow m, Complex.norm_zpow] at hle
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
  · intro hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hgt
    have hle := hbound (n : ℤ)
    rw [zpow_natCast] at hle
    exact (not_lt_of_ge hle) hn
  · intro hlt
    have hpos : 0 < ‖f (ρ F)‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B ((one_lt_inv₀ hpos).2 hlt)
    have hle := hbound (-(n : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
    exact (not_lt_of_ge hle) hn
