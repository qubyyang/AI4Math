import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

theorem Conjectures.GeneralizedRamanujan.CompactReflection : (by
  classical
  exact ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] (f : X → Y) (s : Set X), Topology.IsClosedEmbedding f → IsCompact (closure (f '' s)) → IsCompact (closure s)) := by
  intro X Y _ _ _ f s hf hs
  rw [hf.closure_image_eq s] at hs
  exact hf.isEmbedding.isCompact_iff.mpr hs
