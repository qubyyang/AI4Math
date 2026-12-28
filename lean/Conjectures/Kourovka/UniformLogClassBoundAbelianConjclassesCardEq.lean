import Mathlib

theorem Conjectures.Kourovka.UniformLogClassBoundAbelianConjclassesCardEq : (∀ (G : Type) [CommGroup G] [Fintype G], Nat.card (ConjClasses G) = Nat.card G) := by
  intro G _ _
  refine (Nat.card_congr (Equiv.ofBijective (ConjClasses.mk : G → ConjClasses G) ⟨?_, ?_⟩)).symm
  · intro a b hab
    exact isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)
  · intro c
    exact Quot.inductionOn c fun a => ⟨a, rfl⟩
