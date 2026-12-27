import Mathlib

/-- The root-action gluing step in Volume II, V5 (line 106), of
`function-field-ramanujan-and-reciprocity`: the action on spanning vectors
determines each endomorphism and forces the multiplication law.
See `04-temperedness/paper.md` at revision `9eae387a1d9a97f76bf88f0f92381f17e39277b2`.
-/
theorem Conjectures.GeneralizedRamanujan.SpanningActionDescent : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (G X J : Type) [Group G] [MulAction G X] (v : X → V) (s : J → G) (T : J → Module.End ℂ V), Submodule.span ℂ (Set.range v) = ⊤ → Submonoid.closure (Set.range s) = ⊤ → (∀ j x, T j (v x) = v (s j • x)) → ∃! ρ : G →* Module.End ℂ V, (∀ g x, ρ g (v x) = v (g • x)) ∧ ∀ j, ρ (s j) = T j) := by
  classical
  intro V _ _ G X J _ _ v s T hspan hclosure hT
  let Realizes (g : G) (A : Module.End ℂ V) : Prop :=
    ∀ x, A (v x) = v (g • x)
  have unique {g : G} {A B : Module.End ℂ V}
      (hA : Realizes g A) (hB : Realizes g B) : A = B :=
    LinearMap.ext_on_range hspan fun x => (hA x).trans (hB x).symm
  have realizesOne : Realizes 1 1 := by
    intro x
    change v x = v ((1 : G) • x)
    rw [one_smul]
  have realizesMul {g h : G} {A B : Module.End ℂ V}
      (hA : Realizes g A) (hB : Realizes h B) : Realizes (g * h) (A * B) := by
    intro x
    change A (B (v x)) = v ((g * h) • x)
    rw [hB x, hA (h • x), mul_smul]
  have existsRealization (g : G) : ∃ A, Realizes g A := by
    have hg : g ∈ Submonoid.closure (Set.range s) := by
      rw [hclosure]
      exact Submonoid.mem_top g
    refine Submonoid.closure_induction
      (motive := fun k _ => ∃ A, Realizes k A) ?_ ?_ ?_ hg
    · rintro _ ⟨j, rfl⟩
      exact ⟨T j, hT j⟩
    · exact ⟨1, realizesOne⟩
    · rintro g h _ _ ⟨A, hA⟩ ⟨B, hB⟩
      exact ⟨A * B, realizesMul hA hB⟩
  let A (g : G) : Module.End ℂ V := Classical.choose (existsRealization g)
  have hA (g : G) : Realizes g (A g) := Classical.choose_spec (existsRealization g)
  let ρ : G →* Module.End ℂ V :=
    { toFun := A
      map_one' := unique (hA 1) realizesOne
      map_mul' := fun g h => unique (hA (g * h)) (realizesMul (hA g) (hA h)) }
  refine ⟨ρ, ⟨hA, fun j => unique (hA (s j)) (hT j)⟩, ?_⟩
  intro σ hσ
  apply MonoidHom.ext
  intro g
  exact unique (hσ.1 g) (hA g)
