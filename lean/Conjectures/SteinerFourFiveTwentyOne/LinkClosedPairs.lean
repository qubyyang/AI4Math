import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

theorem Conjectures.SteinerFourFiveTwentyOne.LinkClosedPairs : (by
    classical
    exact
      ∀ X : Finset (Fin 21), ∀ M : Finset (Finset (Fin 21)),
      let perfect := fun H : Finset (Finset (Fin 21)) => (∀ e ∈ H, e.card = 2) ∧
        (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) ∧ H.biUnion id = X
      perfect M → ∀ S ⊆ X, (∀ e ∈ M, e ⊆ S ∨ Disjoint e S) →
      (M.filter (fun e => e ⊆ S)).biUnion id = S) := by
  intro X M
  dsimp only
  intro hM S hSX hclosed
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    have heS : e ⊆ S := (Finset.mem_filter.mp he).2
    exact heS hxe
  · intro hx
    have hxX : x ∈ X := hSX hx
    rw [← hM.2.2] at hxX
    rcases Finset.mem_biUnion.mp hxX with ⟨e, he, hxe⟩
    have heS : e ⊆ S := by
      rcases hclosed e he with heS | hd
      · exact heS
      · exact False.elim (Finset.disjoint_left.mp hd hxe hx)
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heS⟩, hxe⟩
