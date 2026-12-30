import Mathlib.LinearAlgebra.Dual.Lemmas

theorem Conjectures.LanglandsBridges.DanusDoublePoleDualTest : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
      [Module k W] [FiniteDimensional k W] (T : V →ₗ[k] W) (D : Submodule k W),
      (∀ l : Module.Dual k W, l.comp T = 0 → l = 0) →
      ∃ s : D →ₗ[k] V, (∀ w, T (s w) = w.val) ∧
        LinearMap.range s ⊔ LinearMap.ker T = D.comap T ∧
        Disjoint (LinearMap.range s) (LinearMap.ker T)) := by
  classical
  intro k V W _ _ _ _ _ _ T D h
  have hdual : Function.Injective T.dualMap :=
    LinearMap.ker_eq_bot.mp ((LinearMap.ker_eq_bot' (f := T.dualMap)).mpr h)
  have hsurj : Function.Surjective T := LinearMap.dualMap_injective_iff.mp hdual
  obtain ⟨g, hg⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let s : D →ₗ[k] V := g.comp D.subtype
  have hs (w : D) : T (s w) = w.val := by
    exact DFunLike.congr_fun hg w.val
  refine ⟨s, hs, ?_, ?_⟩
  · apply le_antisymm
    · refine sup_le ?_ (LinearMap.ker_le_comap T)
      intro x hx
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hx
      change T (s w) ∈ D
      rw [hs w]
      exact w.property
    · intro x hx
      let w : D := ⟨T x, Submodule.mem_comap.mp hx⟩
      have hker : x - s w ∈ LinearMap.ker T := by
        apply LinearMap.mem_ker.mpr
        rw [map_sub, hs w]
        exact sub_self (T x)
      have hmem : (x - s w) + s w ∈ LinearMap.range s ⊔ LinearMap.ker T :=
        (LinearMap.range s ⊔ LinearMap.ker T).add_mem
          (Submodule.mem_sup_right hker)
          (Submodule.mem_sup_left (LinearMap.mem_range_self s w))
      simpa only [sub_add_cancel] using hmem
  · apply LinearMap.disjoint_ker.mpr
    intro x hx hTx
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hx
    have hw : w = 0 := Subtype.ext ((hs w).symm.trans hTx)
    rw [hw, map_zero]
