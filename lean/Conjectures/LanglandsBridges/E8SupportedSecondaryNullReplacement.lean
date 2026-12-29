import Mathlib

theorem Conjectures.LanglandsBridges.E8SupportedSecondaryNullReplacement : (by
  classical
  exact
    ∀ (E J : Type) [Field E] [CharZero E] [Nonempty J]
      (A U L : Fin 3 → Type)
      [∀ i, AddCommGroup (A i)] [∀ i, Module E (A i)]
      [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)]
      [∀ i, AddCommGroup (L i)] [∀ i, Module E (L i)]
      (dA : A 1 →ₗ[E] A 2)
      (dU0 : U 0 →ₗ[E] U 1) (dU : U 1 →ₗ[E] U 2)
      (dL0 : L 0 →ₗ[E] L 1) (dL : L 1 →ₗ[E] L 2)
      (r : ∀ i, A i →ₗ[E] U i) (s : ∀ i, U i →ₗ[E] L i)
      (f u : A 2) (graph normal : A 1)
      (ini : U 1) (geom : J → L 1),
      let D : (A 1 × U 0) →ₗ[E] (A 2 × U 1) :=
        (dA.comp (LinearMap.fst E (A 1) (U 0))).prod
          (((r 1).comp (LinearMap.fst E (A 1) (U 0))) -
            (dU0.comp (LinearMap.snd E (A 1) (U 0))))
      let q := (LinearMap.range D).mkQ
      dU.comp dU0 = 0 →
      dL.comp dL0 = 0 →
      dU.comp (r 1) = (r 2).comp dA →
      dL0.comp (s 0) = (s 1).comp dU0 →
      dL.comp (s 1) = (s 2).comp dU →
      dA graph = f → dA normal = f →
      dU ini = r 2 u →
      (∀ j, dL (geom j) = s 2 (r 2 u)) →
      (∀ j, s 1 ini - geom j - (-12 : E) • s 1 (r 1 (graph - normal)) ∈
        LinearMap.range dL0) →
      ∃ (z : A 1) (repl : U 1),
        dA z = 0 ∧ z = (-12 : E) • (graph - normal) ∧
        (∀ j, s 1 ini - geom j - s 1 (r 1 z) ∈ LinearMap.range dL0) ∧
        repl = ini - r 1 z ∧ dU repl = r 2 u ∧
        q (u, repl) = q (u, ini) ∧
        (∀ j, ∃ t : L 0, s 1 repl - geom j = dL0 t)) := by
  intro E J _ _ _ A U L _ _ _ _ _ _ dA dU0 dU dL0 dL r s f u graph normal ini geom
  intro D q _ _ hr _ _ hg hn hi _ hgeom
  let z := (-12 : E) • (graph - normal)
  have hz : dA z = 0 := by
    simp only [z, map_smul, map_sub, hg, hn, sub_self, smul_zero]
  have hlocal (j : J) : s 1 ini - geom j - s 1 (r 1 z) ∈ LinearMap.range dL0 := by
    unfold z
    rw [map_smul, map_smul]
    exact hgeom j
  refine ⟨z, ini - r 1 z, hz, rfl, hlocal, rfl, ?_, ?_, ?_⟩
  · have hzero : dU (r 1 z) = 0 := by
      change (dU.comp (r 1)) z = 0
      rw [hr, LinearMap.comp_apply, hz, map_zero]
    rw [map_sub, hi, hzero, sub_zero]
  · symm
    unfold q
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply]
    apply (Submodule.Quotient.eq (LinearMap.range D)).mpr
    refine ⟨(z, 0), ?_⟩
    change (dA z, r 1 z - dU0 0) = (u - u, ini - (ini - r 1 z))
    rw [hz, map_zero, sub_zero, sub_self, sub_sub_cancel]
  · intro j
    obtain ⟨t, ht⟩ := hlocal j
    refine ⟨t, ?_⟩
    rw [map_sub, sub_right_comm, ht]
