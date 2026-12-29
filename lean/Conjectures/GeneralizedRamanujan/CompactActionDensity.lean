import Mathlib

theorem Conjectures.GeneralizedRamanujan.CompactActionDensity : (by
  classical
  exact ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (a : G →* Equiv.Perm X) (H : Subgroup G),
    a.ker ≤ H → (∀ x y : X, IsClopen {g : G | a g x = y}) →
    (Dense (H : Set G) ↔ ∀ g : G, ∀ S : Finset X, ∃ h : H, ∀ x ∈ S, a h.val x = a g x)) := by
  classical
  intro G X _ _ _ _ a H hker hf
  constructor
  · intro hd g S
    let F := fun x : X => {u : G | a u x = a g x}
    have ho : IsOpen (⋂ x ∈ S, F x) :=
      isOpen_biInter_finset fun x _ => (hf x (a g x)).isOpen
    have hg : g ∈ ⋂ x ∈ S, F x :=
      Set.mem_iInter₂.mpr fun _ _ => rfl
    obtain ⟨u, hu, hH⟩ := mem_closure_iff.mp (hd g) _ ho hg
    exact ⟨⟨u, hH⟩, fun x hx => Set.mem_iInter₂.mp hu x hx⟩
  · intro ha g
    let F := fun x : X => {u : G | a u x = a g x}
    have hc : IsCompact (closure (H : Set G)) := isClosed_closure.isCompact
    have hfin : ∀ S : Finset X, (closure (H : Set G) ∩ ⋂ x ∈ S, F x).Nonempty := by
      intro S
      obtain ⟨u, hu⟩ := ha g S
      exact ⟨u.val, subset_closure u.property, Set.mem_iInter₂.mpr hu⟩
    obtain ⟨u, hu, he⟩ := hc.inter_iInter_nonempty F
      (fun x => (hf x (a g x)).isClosed) hfin
    have eq : a u = a g := Equiv.ext fun x => Set.mem_iInter.mp he x
    have hk : u⁻¹ * g ∈ a.ker := by
      change a (u⁻¹ * g) = 1
      rw [map_mul, map_inv, eq, inv_mul_cancel]
    have hv : u⁻¹ * g ∈ H.topologicalClosure :=
      subset_closure (show u⁻¹ * g ∈ (H : Set G) from hker hk)
    change g ∈ H.topologicalClosure
    simpa only [mul_inv_cancel_left] using H.topologicalClosure.mul_mem hu hv
