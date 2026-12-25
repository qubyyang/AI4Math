import Mathlib.Data.Fintype.EquivFin

theorem Conjectures.MolsTen.LatinRectangleLastRow : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (r₀ : ι), (∀ r : ι, r ≠ r₀ → ∀ c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, r₁ ≠ r₀ → r₂ ≠ r₀ → X r₁ c = X r₂ c → r₁ = r₂) → ∃! Y : ι → ι → ι, (∀ r c : ι, r ≠ r₀ → Y r c = X r c) ∧ (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂)) := by
  intro ι _ _ X r₀ hrow hcol
  let _ : Nonempty ι := ⟨r₀⟩
  have missing (f : ι → ι) : ∃ a : ι, ∀ r : ι, r ≠ r₀ → f r ≠ a := by
    by_cases hs : Function.Surjective f
    · have hi : Function.Injective f := Finite.injective_iff_surjective.mpr hs
      exact ⟨f r₀, fun r hr he => hr (hi he)⟩
    · by_contra hn
      apply hs
      intro a
      by_contra ha
      exact hn ⟨a, fun r _ he => ha ⟨r, he⟩⟩
  let last (c : ι) := Classical.choose (missing (fun r => X r c))
  have fresh (c r : ι) (hr : r ≠ r₀) : X r c ≠ last c :=
    Classical.choose_spec (missing (fun i => X i c)) r hr
  let Y (r c : ι) := if r = r₀ then last c else X r c
  have keep (r c : ι) (hr : r ≠ r₀) : Y r c = X r c := by simp [Y, hr]
  have fill (c : ι) : Y r₀ c = last c := by simp [Y]
  have col (c : ι) : Function.Injective (fun r => Y r c) := by
    intro r s he
    change Y r c = Y s c at he
    by_cases hr : r = r₀
    · subst r
      by_cases hs : s = r₀
      · exact hs.symm
      · rw [fill, keep s c hs] at he
        exact (fresh c s hs he.symm).elim
    · rw [keep r c hr] at he
      by_cases hs : s = r₀
      · subst s
        rw [fill] at he
        exact (fresh c r hr he).elim
      · rw [keep s c hs] at he
        exact hcol r s c hr hs he
  have forced (c a : ι) (ha : ∀ r : ι, r ≠ r₀ → X r c ≠ a) : Y r₀ c = a := by
    obtain ⟨r, hr⟩ := Finite.surjective_of_injective (col c) a
    by_cases h : r = r₀
    · subst r
      exact hr
    · exact (ha r h ((keep r c h).symm.trans hr)).elim
  have lastRow : Function.Injective (Y r₀) := by
    apply (Finite.injective_iff_surjective (f := Y r₀)).mpr
    intro a
    obtain ⟨c, hc⟩ := missing (fun r => Function.invFun (X r) a)
    refine ⟨c, forced c a ?_⟩
    intro r hr he
    have hinj : Function.Injective (X r) := fun i j hij => hrow r hr i j hij
    apply hc r hr
    change Function.invFun (X r) a = c
    rw [← he]
    exact Function.leftInverse_invFun hinj c
  refine ⟨Y, ⟨keep, ?_, fun r s c he => col c he⟩, ?_⟩
  · intro r i j he
    by_cases hr : r = r₀
    · subst r
      exact lastRow he
    · rw [keep r i hr, keep r j hr] at he
      exact hrow r hr i j he
  · intro Z hZ
    funext r c
    by_cases hr : r = r₀
    · subst r
      symm
      apply forced
      intro s hs he
      exact hs (hZ.2.2 s r₀ c ((hZ.1 s c hs).trans he))
    · exact (hZ.1 r c hr).trans (keep r c hr).symm
