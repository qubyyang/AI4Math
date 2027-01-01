import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

theorem Conjectures.SteinerFourFiveTwentyOne.LinkInternalWitness : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 19 → ∀ D : Finset (Finset (Fin 21)), D ⊆ Y.powersetCard 3 →
      (∀ e ∈ Y.powersetCard 2, ∃! T : Finset (Fin 21), T ∈ D ∧ e ⊆ T) →
      ∀ B ∈ D, ∀ p ∈ B, ∀ S ⊆ Y, p ∉ S →
      (∀ x ∈ S, ∃ T ∈ D, p ∈ T ∧ x ∈ T ∧ T.erase p ⊆ S) →
      (∀ T ∈ D, p ∈ T → T.erase p ⊆ S ∨ Disjoint (T.erase p) S) ∧
      ((∃ y ∈ B, y ≠ p ∧ y ∉ S) → Disjoint B S)) := by
  classical
  intro Y _ D hD hUnique B hB p hpB S hSY hpS hInternal
  have hpY : p ∈ Y := (Finset.mem_powersetCard.mp (hD hB)).1 hpB
  have linkSubset : ∀ T ∈ D, p ∈ T → ∀ x ∈ T.erase p, x ∈ S → T.erase p ⊆ S := by
    intro T hTD hpT x hxErase hxS
    obtain ⟨hxp, hxT⟩ := Finset.mem_erase.mp hxErase
    have pairSubset {A : Finset (Fin 21)} (hpA : p ∈ A) (hxA : x ∈ A) :
        ({p, x} : Finset (Fin 21)) ⊆ A :=
      Finset.insert_subset_iff.mpr ⟨hpA, Finset.singleton_subset_iff.mpr hxA⟩
    have hPair : ({p, x} : Finset (Fin 21)) ∈ Y.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨pairSubset hpY (hSY hxS), Finset.card_pair hxp.symm⟩
    obtain ⟨U, hUD, hpU, hxU, hUS⟩ := hInternal x hxS
    obtain ⟨V, _, hV⟩ := hUnique _ hPair
    have hTV : T = V := hV T ⟨hTD, pairSubset hpT hxT⟩
    have hUV : U = V := hV U ⟨hUD, pairSubset hpU hxU⟩
    rw [hTV.trans hUV.symm]
    exact hUS
  refine ⟨?_, ?_⟩
  · intro T hTD hpT
    by_cases hSub : T.erase p ⊆ S
    · exact Or.inl hSub
    · apply Or.inr
      apply Finset.disjoint_left.mpr
      intro x hxErase hxS
      exact hSub (linkSubset T hTD hpT x hxErase hxS)
  · rintro ⟨y, hyB, hyp, hyS⟩
    apply Finset.disjoint_left.mpr
    intro x hxB hxS
    have hxp : x ≠ p := by
      intro h
      exact hpS (h ▸ hxS)
    have hSub := linkSubset B hB hpB x (Finset.mem_erase.mpr ⟨hxp, hxB⟩) hxS
    exact hyS (hSub (Finset.mem_erase.mpr ⟨hyp, hyB⟩))
