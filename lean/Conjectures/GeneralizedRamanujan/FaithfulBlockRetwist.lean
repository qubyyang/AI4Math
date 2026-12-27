import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Group.Basic
import Conjectures.GeneralizedRamanujan.CompactReflection

/-- The compactness step in C3 (generic temperedness) of the manuscript,
`04-temperedness/paper.md`, line 334. The degree relation gives purity of
the twist. Multiplying by its integer powers preserves the coordinate
norms, and the faithful closed embedding reflects compactness back to `H`.
https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L334
-/
theorem Conjectures.GeneralizedRamanujan.FaithfulBlockRetwist : (by
  classical
  exact ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (W : Type) [Group W] (I : Type) (E : H → I → ℂ) (b : W → H) (a : I → W → ℂ) (z u : I → ℂ) (d : I → ℕ) (n : I → W → ℤ), Topology.IsClosedEmbedding E → (∀ i, IsCompact (closure (Set.range (a i)))) → (∀ i, 0 < d i ∧ ‖u i‖ = 1 ∧ ‖z i ^ d i * u i‖ = 1) → (∀ w i, E (b w) i = z i ^ (n i w) * a i w) → (∀ i, ‖z i‖ = 1) ∧ IsCompact (closure (Set.range b))) := by
  intro H _ _ _ _ W _ I E b a z u d n hE ha hDegree hTwist
  have hPure (i : I) : ‖z i‖ = 1 := by
    obtain ⟨hd, hu, hprod⟩ := hDegree i
    rw [Complex.norm_mul, Complex.norm_pow, hu, mul_one] at hprod
    apply (pow_left_inj₀ (norm_nonneg (z i)) zero_le_one (Nat.ne_of_gt hd)).mp
    rwa [one_pow]
  have hNorm (w : W) (i : I) : ‖E (b w) i‖ = ‖a i w‖ := by
    rw [hTwist w i, Complex.norm_mul, Complex.norm_zpow, hPure i, one_zpow, one_mul]
  have hBound (i : I) : ∃ R : ℝ, ∀ x ∈ closure (Set.range (a i)), ‖x‖ ≤ R :=
    (ha i).isBounded.exists_norm_le
  let R (i : I) : ℝ := Classical.choose (hBound i)
  let K : Set (I → ℂ) := {x | ∀ i, x i ∈ Metric.closedBall (0 : ℂ) (R i)}
  have hK : IsCompact K :=
    isCompact_pi_infinite (fun i => isCompact_closedBall (0 : ℂ) (R i))
  have hImage : E '' Set.range b ⊆ K := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    change ∀ i, E (b w) i ∈ Metric.closedBall (0 : ℂ) (R i)
    intro i
    apply mem_closedBall_zero_iff.mpr
    rw [hNorm w i]
    exact Classical.choose_spec (hBound i) _ (subset_closure (Set.mem_range_self w))
  refine ⟨hPure, Conjectures.GeneralizedRamanujan.CompactReflection H (I → ℂ) E
    (Set.range b) hE ?_⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hImage hK.isClosed)
