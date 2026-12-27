import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Irreducible

theorem Conjectures.GeneralizedRamanujan.OpenOrbit : (by
  classical
  exact ∀ (G X : Type) [Group G] [MulAction G X] [TopologicalSpace X] [IrreducibleSpace X] (x y : X), IsOpen (MulAction.orbit G x) → IsOpen (MulAction.orbit G y) → ∃ g : G, g • x = y) := by
  intro G X _ _ _ _ x y hx hy
  obtain ⟨z, hzx, hzy⟩ := nonempty_preirreducible_inter hx hy
    (MulAction.nonempty_orbit (M := G) x) (MulAction.nonempty_orbit (M := G) y)
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hzx
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.mp hzy
  exact ⟨b⁻¹ * a, by rw [mul_smul, ha, ← hb, inv_smul_smul]⟩
