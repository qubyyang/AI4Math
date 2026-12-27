import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Separation.Hausdorff
import Conjectures.GeneralizedRamanujan.OpenOrbit

/-- The transport step in C3 (generic temperedness) of the manuscript
`function-field-ramanujan-and-reciprocity`, `04-temperedness/paper.md`, line 336
at revision `9eae387a1d9a97f76bf88f0f92381f17e39277b2`.
The parameter space `X` carries the monodromy data through `B`. The open orbits
provide a transporter, and equivariance puts the transported monodromy range
inside the compact conjugate of the original closure. -/
theorem Conjectures.GeneralizedRamanujan.CompletionTransport : (by
  classical
  exact ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (W : Type) [Group W] (G X : Type) [Group G] [TopologicalSpace X] [IrreducibleSpace X] [MulAction G X] (j : G →* H) (B : X → W → H) (x y : X), (∀ g t w, B (g • t) w = j g * B t w * (j g)⁻¹) → IsOpen (MulAction.orbit G x) → IsOpen (MulAction.orbit G y) → IsCompact (closure (Set.range (B x))) → (∃ g : G, g • x = y ∧ ∀ w, B y w = j g * B x w * (j g)⁻¹) ∧ IsCompact (closure (Set.range (B y)))) := by
  intro H _ _ _ _ W _ G X _ _ _ _ j B x y hEquiv hx hy hCompact
  obtain ⟨g, hg⟩ := Conjectures.GeneralizedRamanujan.OpenOrbit G X x y hx hy
  have hBy (w : W) : B y w = j g * B x w * (j g)⁻¹ := by
    rw [← hg]
    exact hEquiv g x w
  refine ⟨⟨g, hg, hBy⟩, ?_⟩
  let c : H → H := fun z => j g * z * (j g)⁻¹
  have hc : Continuous c := (continuous_id.const_mul (j g)).mul_const (j g)⁻¹
  have hImage := hCompact.image hc
  refine hImage.of_isClosed_subset isClosed_closure (closure_minimal ?_ hImage.isClosed)
  rintro _ ⟨w, rfl⟩
  exact ⟨B x w, subset_closure (Set.mem_range_self w), (hBy w).symm⟩
