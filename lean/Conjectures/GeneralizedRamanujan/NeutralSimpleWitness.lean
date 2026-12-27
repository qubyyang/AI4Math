import Mathlib.RingTheory.SimpleModule.Basic

/-- The neutral-witness step in C3 of the function-field Ramanujan and reciprocity
manuscript (`02-local-parameters/paper.md`, revision `9eae387a`, line 462).
Applying the neutral projection to the sum of the witnesses gives back the
original embedding. A nonzero projected component is injective by simplicity
for the ordinary Hecke action, represented here by the `R`-module structure. -/
theorem Conjectures.GeneralizedRamanujan.NeutralSimpleWitness : (by
  classical
  exact ∀ (R V W : Type) [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [IsSimpleModule R W] (I : Type) [Fintype I] (P : Module.End R V) (E : I → Module.End R V) (j : W →ₗ[R] V), Function.Injective j → P*P=P → (∀ w, P (j w)=j w) → (∀ i, E i * E i=E i) → (∑ i, E i)=1 → ∃ i, Function.Injective ((E i).comp j) ∧ Function.Injective (P.comp ((E i).comp j))) := by
  classical
  intro R V W _ _ _ _ _ _ I _ P E j hj _hP hPj _hE hsum
  let g (i : I) : W →ₗ[R] V := P.comp ((E i).comp j)
  have hdecomp (w : W) : j w = ∑ i, g i w := by
    calc
      j w = P (j w) := (hPj w).symm
      _ = P ((∑ i, E i) (j w)) :=
        congrArg (fun A : Module.End R V => P (A (j w))) hsum.symm
      _ = ∑ i, g i w := by
        simp only [g, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  have hex : ∃ i, g i ≠ 0 := by
    by_contra h
    have hz (i : I) : g i = 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    letI : Nontrivial W := IsSimpleModule.nontrivial R W
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hjw : j w = 0 := by
      rw [hdecomp w]
      simp only [hz, LinearMap.zero_apply, Finset.sum_const_zero]
    exact hw (hj (hjw.trans (j.map_zero).symm))
  obtain ⟨i, hi⟩ := hex
  have hgi : Function.Injective (g i) := LinearMap.injective_of_ne_zero hi
  refine ⟨i, ?_, hgi⟩
  intro x y hxy
  exact hgi (congrArg (fun v : V => P v) hxy)
